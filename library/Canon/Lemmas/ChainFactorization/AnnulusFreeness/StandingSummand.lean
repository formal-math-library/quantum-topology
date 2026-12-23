/-
Standing factors in the presence of summands.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.StandingFactor
import Canon.Lemmas.ChainFactorization.DerivedExtension.ShiftPairing
import Canon.Lemmas.ChainFactorization.DerivedExtension.Summand

/-!
# Exactness with standing factors

Let `κ : c → b` be a closed morphism in the target of a monoidal dg functor `f` with free
presentations.  If composition with `κ ⊗ f t` is a quasi-isomorphism onto a summand for every `t`,
then composition with `κ ⊗ b'` is a quasi-isomorphism onto the composites of the elements of these
summands, for every `b'`.

## Main definitions

* `ChainFactorization.AnnulusFreeness.StandingSummand`: summands closed under composition.
* `ChainFactorization.AnnulusFreeness.StandingSummand.total`: the composites of their elements.

## Main results

* `ChainFactorization.AnnulusFreeness.FreePresentation.injective_coendMapRight`: flatness.
* `ChainFactorization.AnnulusFreeness.StandingSummand.exists_isHomologyIso_total`: exactness.
-/

universe w u v

noncomputable section

namespace ChainFactorization.AnnulusFreeness

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory DerivedExtension
open DerivedExtension.GComplex
open scoped TensorProduct DirectSum Classical

/-- **Tensoring with a freely presented functor keeps injections.** -/
theorem FreePresentation.injective_coendMapRight {R : Type w} [CommRing R] {A : Type u}
    [Category.{v} A] [Preadditive A] [Linear R A] [ChainDGCategory R A]
    [DGSymmetricMonoidalCategory R A] {P : ContravariantFunctor.{w, u, v, u} R A}
    (F : FreePresentation P) {N N' : LeftModule.{w, v, u, u} R A} {φ : N ⟶ N'}
    (hφ : ∀ a, Function.Injective (φ.app a)) : Function.Injective (coendMapRight P φ) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => F.eq_zero_of_component N fun i => ?_
  obtain ⟨y, hy⟩ : ∃ y, F.pieceMk N i y = F.component N i z := Submodule.mkQ_surjective _ _
  have h := F.component_coendMapRight N φ z i
  rw [hz, map_zero, ← hy, F.pieceMap_pieceMk] at h
  have h' := normalisation_apply_of_mem (fun j _ => F.unitEnd_idem N' i j)
    (F.unitEnd_pairwise N' i) ((Submodule.Quotient.mk_eq_zero _).1 h.symm)
  have e := LinearMap.congr_fun (comp_normalisation (l := List.finRange (F.numUnits i))
    fun j _ => F.app_comp_unitEnd φ i j) y
  have h₀ := hφ (F.target i) ((e.trans h').trans (map_zero _).symm)
  rw [← hy]
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  simpa [h₀] using sub_normalisation_mem (F.unitEnd N i) (List.finRange (F.numUnits i)) y

variable {R : Type u} [CommRing R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u} [Category.{u} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
  (f : DGSymmetricMonoidalFunctor R A B)

section Sign

variable {C : Type u} [Category.{u} C] [Preadditive C] [Linear R C] [ChainDGCategory R C]

variable (R) in
/-- The sign that makes composition with a morphism of degree `-k` a morphism of modules. -/
abbrev koszulSign (k : ℤ) (x y : C) : (x ⟶ y) →ₗ[R] (x ⟶ y) :=
  (GComplex.hom x y).scale fun n => koszul R (k * n)

theorem koszulSign_koszulSign {k : ℤ} {x y : C} (z : x ⟶ y) :
    koszulSign R k x y (koszulSign R k x y z) = z := by
  refine LinearMap.congr_fun ((GComplex.hom x y).hom_ext (f := koszulSign R k x y ∘ₗ
    koszulSign R k x y) (g := LinearMap.id) fun n z hz => ?_) z
  rw [LinearMap.comp_apply, scale_apply _ _ hz, map_smul, scale_apply _ _ hz, smul_smul,
    koszul_self, one_smul, LinearMap.id_apply]

theorem koszulSign_d {k : ℤ} {x y : C} (z : x ⟶ y) :
    koszulSign R k x y (d x y z) = koszul R k • d x y (koszulSign R k x y z) := by
  refine LinearMap.congr_fun ((GComplex.hom x y).hom_ext (f := koszulSign R k x y ∘ₗ d x y)
    (g := koszul R k • d x y ∘ₗ koszulSign R k x y) fun n z hz => ?_) z
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, scale_apply _ _ hz,
    map_smul, scale_apply _ _ ((GComplex.hom x y).d_mem hz), smul_smul, ← koszul_add]
  exact congrArg (· • _) (koszul_congr ⟨-k, by ring⟩)

/-- Composition with a morphism of degree `-k` commutes with morphisms of the other factor. -/
theorem koszulSign_comp {k : ℤ} {b c x t t' : B} {κ : c ⟶ b} (hκ : κ ∈ homDeg c b (-k))
    (w : x ⟶ tensorObj c t) (ψ : t ⟶ t') :
    koszulSign R k _ _ (w ≫ tensorHom (𝟙 c) ψ) ≫ tensorHom κ (𝟙 t') =
      (koszulSign R k _ _ w ≫ tensorHom κ (𝟙 t)) ≫ tensorHom (𝟙 b) ψ := by
  refine DirectSum.Decomposition.inductionOn (homDeg t t') (by simp) (fun {p} ψ => ?_)
    (fun ψ ψ' h h' => by simp only [map_add, Preadditive.comp_add, Preadditive.add_comp, h, h']) ψ
  refine DirectSum.Decomposition.inductionOn (homDeg x (tensorObj c t)) (by simp)
    (fun {n} w => ?_)
    (fun w w' h h' => by simp only [map_add, Preadditive.add_comp, h, h']) w
  rw [scale_apply (GComplex.hom x (tensorObj c t')) _ (comp_mem w.2 (tensorHom_id_mem ψ.2)),
    scale_apply (GComplex.hom x (tensorObj c t)) _ w.2, Linear.smul_comp, Linear.smul_comp,
    Linear.smul_comp, Category.assoc, Category.assoc, tensorHom_comp _ _ (id_mem c) (id_mem t'),
    tensorHom_comp _ _ hκ ψ.2, zero_mul, Int.negOnePow_zero, one_smul, Category.id_comp,
    Category.comp_id, Category.comp_id, Category.id_comp, negOnePow_smul (R := R),
    Linear.comp_smul, smul_smul, ← koszul_add]
  exact congrArg (· • _) (koszul_congr ⟨k * p, by ring⟩)

end Sign

/-- Summands of the functors `a ↦ B(f a, b ⊗ f t)` that are closed under composition in `t`. -/
structure StandingSummand (b : B) where
  /-- The summand at `t`. -/
  part : ∀ t : A, Summand (homFunctor f (tensorObj b (f.obj t)))
  proj_comp : ∀ {a t t' : A} (φ : t ⟶ t') (z : f.obj a ⟶ tensorObj b (f.obj t)),
    (part t').proj a ((part t).proj a z ≫ tensorHom (𝟙 b) (f.map φ)) =
      (part t).proj a z ≫ tensorHom (𝟙 b) (f.map φ)

variable {f}

namespace StandingSummand

variable {b : B} (S : StandingSummand f b) (a : A) (k : ℤ)

/-- The elements of the summands as a left module, with degrees raised by `k` and the zero
pairing. -/
@[reducible]
def leftModule : LeftModule.{u, u, u, u} R A where
  obj t := (S.part t).functor.obj a
  deg t n := (S.part t).functor.deg a (n - k)
  decomposition t :=
    (GComplex.shift (GComplex.ofFamily (S.part t).functor.toComplexFamily a) k).decomposition
  d t := (S.part t).functor.d a
  d_mem {t n x} hx := by
    rw [show n - 1 - k = n - k - 1 by ring]
    exact (S.part t).functor.d_mem hx
  d_d {t} := (S.part t).functor.d_d
  act {t t'} := LinearMap.mk₂ R (fun φ z => ⟨z.1 ≫ tensorHom (𝟙 b) (f.map φ),
      (S.part t').mem_range.2 (by rw [← (S.part t).mem_range.1 z.2, S.proj_comp])⟩)
    (fun φ ψ z => Subtype.ext (by simp [f.map_add]))
    (fun c φ z => Subtype.ext (by simp [f.map_smul]))
    (fun φ z w => Subtype.ext (by simp))
    fun c φ z => Subtype.ext (by simp)
  act_mem hφ hz := (standing f (f.obj a) b k).act_mem hφ hz
  d_act z hφ := Subtype.ext ((standing f (f.obj a) b k).d_act z.1 hφ)
  act_id z := Subtype.ext ((standing f (f.obj a) b k).act_id z.1)
  act_comp φ ψ z := Subtype.ext ((standing f (f.obj a) b k).act_comp φ ψ z.1)
  μ _ _ := 0
  μ_mem _ _ := zero_mem _
  d_μ _ _ := by simp
  μ_act _ _ _ _ _ _ := Subtype.ext (by simp)
  μ_assoc _ _ _ := Subtype.ext (by simp)
  μ_braiding _ _ := Subtype.ext (by simp)

/-- The inclusion of the summands. -/
def incl : S.leftModule a k ⟶ standing f (f.obj a) b k where
  app _ := Submodule.subtype _
  app_mem h := h
  d_app _ := rfl
  app_act _ _ := rfl
  app_μ _ _ := rfl

variable {a k}

/-- Composition with `κ`, with signs, as a morphism of left modules. -/
def capHom {c : B} {κ : c ⟶ b} (hκ : κ ∈ homDeg c b (-k)) (hd : d c b κ = 0)
    (h : ∀ t z, (S.part t).proj a (z ≫ tensorHom κ (𝟙 (f.obj t))) =
      z ≫ tensorHom κ (𝟙 (f.obj t))) : standing f (f.obj a) c 0 ⟶ S.leftModule a k where
  app t := (((Linear.rightComp R _ (tensorHom κ (𝟙 (f.obj t)))).codRestrict _
    fun z => (S.part t).mem_range.2 (h t z)) ∘ₗ koszulSign R k _ _)
  app_mem {t n z} hz := by
    show koszulSign R k _ _ z ≫ tensorHom κ (𝟙 _) ∈ homDeg _ _ (n - k)
    have hz' : z ∈ homDeg (f.obj a) (tensorObj c (f.obj t)) n := by simpa using hz
    rw [scale_apply (GComplex.hom _ _) _ hz', Linear.smul_comp, sub_eq_add_neg,
      ← add_zero (n + -k), add_assoc]
    exact Submodule.smul_mem _ _ (comp_mem hz' (tensorHom_mem hκ (id_mem _)))
  d_app {t} z := Subtype.ext (by
    show koszulSign R k _ _ (d _ _ z) ≫ tensorHom κ (𝟙 _) =
      d _ _ (koszulSign R k _ _ z ≫ tensorHom κ (𝟙 _))
    have h₁ : tensorHom κ (𝟙 (f.obj t)) ∈ homDeg _ _ (-k) := by
      simpa using tensorHom_mem hκ (id_mem (f.obj t))
    have h₂ : d _ _ (tensorHom κ (𝟙 (f.obj t))) = 0 := by
      rw [d_tensorHom _ hκ, hd, map_zero, LinearMap.zero_apply, zero_add,
        show d _ _ (𝟙 (f.obj t)) = 0 from (closed B).id_mem _, map_zero, smul_zero]
    rw [d_comp _ h₁, h₂, Limits.comp_zero, zero_add, koszulSign_d, Linear.smul_comp,
      negOnePow_smul (R := R)]
    exact congrArg (· • _) (koszul_congr ⟨k, by ring⟩))
  app_act φ z := Subtype.ext (koszulSign_comp hκ z (f.map φ))
  app_μ _ _ := by simp

variable (a) in
/-- The composites of elements of the summands with morphisms to `b'`. -/
def total (b' : B) : Submodule R (f.obj a ⟶ tensorObj b b') :=
  ⨆ (t : A) (y : f.obj t ⟶ b'), (LinearMap.range ((S.part t).proj a)).map
    (Linear.rightComp R (f.obj a) (tensorHom (𝟙 b) y))

variable {S} in
theorem comp_mem_total {b' : B} {t : A} {z : f.obj a ⟶ tensorObj b (f.obj t)}
    (hz : z ∈ LinearMap.range ((S.part t).proj a)) (y : f.obj t ⟶ b') :
    z ≫ tensorHom (𝟙 b) y ∈ S.total a b' :=
  Submodule.mem_iSup_of_mem t (Submodule.mem_iSup_of_mem y (Submodule.mem_map_of_mem hz))

variable (a k) in
/-- Composition, from the tensor product of the summands. -/
def totalComp (b' : B) : coendModule (homFunctor f b') (S.leftModule a k) →ₗ[R] S.total a b' :=
  (standingComp f (f.obj a) b b' k ∘ₗ coendMapRight (homFunctor f b') (S.incl a k)).codRestrict _
    fun z => by
      refine coend_induction _ _ (C := fun z => (standingComp f (f.obj a) b b' k ∘ₗ
        coendMapRight (homFunctor f b') (S.incl a k)) z ∈ S.total a b') ?_ ?_ ?_ z
      · rw [map_zero]
        exact zero_mem _
      · intro t _ _ y z _ _
        rw [LinearMap.comp_apply, coendMapRight_coendClass]
        refine (standingComp_coendClass f (f.obj a) b b' y _).symm ▸ comp_mem_total z.2 y
      · intro z w hz hw
        rw [map_add]
        exact add_mem hz hw

theorem coe_totalComp_coendClass (b' : B) {t : A} (y : f.obj t ⟶ b')
    (z : (S.leftModule a k).obj t) :
    (S.totalComp a k b' (coendClass (homFunctor f b') (S.leftModule a k) t y z)).1 =
      z.1 ≫ tensorHom (𝟙 b) y := by
  show standingComp f (f.obj a) b b' k (coendMapRight (homFunctor f b') (S.incl a k)
    (coendClass (homFunctor f b') (S.leftModule a k) t y z)) = _
  rw [coendMapRight_coendClass]
  exact standingComp_coendClass f (f.obj a) b b' y _

theorem d_totalComp (b' : B) (z : coendModule (homFunctor f b') (S.leftModule a k)) :
    d _ _ (S.totalComp a k b' z).1 =
      (S.totalComp a k b' (coendD (homFunctor f b') (S.leftModule a k) z)).1 :=
  (d_standingComp f (f.obj a) b b' _).trans
    (congrArg _ (coendD_coendMapRight (homFunctor f b') (S.incl a k) z))

/-- Composites with the generators of a presentation suffice. -/
theorem total_eq_iSup {b' : B} (F : FreePresentation (homFunctor f b')) :
    S.total a b' = ⨆ i : F.Index, (LinearMap.range ((S.part (F.target i)).proj a)).map
      (Linear.rightComp R (f.obj a) (tensorHom (𝟙 b) (F.gen i))) := by
  refine le_antisymm (iSup₂_le fun t y => ?_) (iSup_le fun i => ?_)
  · rintro _ ⟨z, hz, rfl⟩
    refine ((F.span_gen t).trans (iSup_le fun i => ?_) : ⊤ ≤ (⨆ i : F.Index, (LinearMap.range
      ((S.part (F.target i)).proj a)).map (Linear.rightComp R (f.obj a)
        (tensorHom (𝟙 b) (F.gen i)))).comap (standingPair f (f.obj a) b b' t |>.flip z))
          (Submodule.mem_top (x := y))
    rintro _ ⟨φ, rfl⟩
    refine Submodule.mem_iSup_of_mem i ⟨z ≫ tensorHom (𝟙 b) (f.map φ), ?_, ?_⟩
    · exact (S.part _).mem_range.2 (by rw [← (S.part t).mem_range.1 hz, S.proj_comp])
    · exact (standingPair_balanced f (f.obj a) b b' φ (F.gen i) z).symm
  · exact le_iSup_of_le (F.target i) (le_iSup_of_le (F.gen i) le_rfl)

section Bijective

variable {F : ∀ b : B, FreePresentation (homFunctor f b)} {s : Splitting f} (D : PairingData F s)
  (hf : ∀ a a' : A, Function.Surjective (f.map : (a ⟶ a') → (f.obj a ⟶ f.obj a')))

include D hf

theorem bijective_totalComp (b' : B) : Function.Bijective (S.totalComp a k b') := by
  refine ⟨fun z w h => (F b').injective_coendMapRight (φ := S.incl a k)
    (fun _ => Subtype.val_injective) ((bijective_standingComp D hf a b b').1
      (congrArg Subtype.val h)), fun z => ?_⟩
  have hle : S.total a b' ≤ (LinearMap.range (S.totalComp a k b')).map (S.total a b').subtype := by
    refine iSup₂_le fun t y => ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, ⟨coendClass (homFunctor f b') (S.leftModule a k) t y ⟨z, hz⟩, rfl⟩,
      S.coe_totalComp_coendClass b' y ⟨z, hz⟩⟩
  obtain ⟨_, ⟨x, rfl⟩, h⟩ := hle z.2
  exact ⟨x, Subtype.ext h⟩

/-- **Standing factors are exact**: if composition with `κ ⊗ f t` is a quasi-isomorphism onto the
summands for all `t`, so is composition with `κ ⊗ b'` onto the composites of their elements. -/
theorem exists_isHomologyIso_total {c : B} {κ : c ⟶ b} (hκ : κ ∈ homDeg c b (-k))
    (hd : d c b κ = 0) (h : ∀ t, ∃ r : (f.obj a ⟶ tensorObj c (f.obj t)) →ₗ[R]
      (S.part t).functor.obj a, (∀ z, (r z).1 = z ≫ tensorHom κ (𝟙 (f.obj t))) ∧
        IsHomologyIso (d _ _) ((shiftFunctor (S.part t).functor k).d a) r) (b' : B) :
    ∃ (r : (f.obj a ⟶ tensorObj c b') →ₗ[R] S.total a b') (dS : S.total a b' →ₗ[R] S.total a b'),
      (∀ z, (r z).1 = z ≫ tensorHom κ (𝟙 b')) ∧ (∀ z, (dS z).1 = koszul R k • d _ _ z.1) ∧
        IsHomologyIso (d _ _) dS r := by
  have h' t z : (S.part t).proj a (z ≫ tensorHom κ (𝟙 (f.obj t))) =
      z ≫ tensorHom κ (𝟙 (f.obj t)) := by
    obtain ⟨r, hr, -⟩ := h t
    rw [← hr]
    exact (S.part t).mem_range.1 (r z).2
  have hs {x y : B} : IsHomologyIso (d x y) (koszul R k • d x y) (koszulSign R k x y) :=
    .of_bijective (LinearMap.ext fun z => koszulSign_d z)
      (Function.bijective_iff_has_inverse.2 ⟨_, koszulSign_koszulSign, koszulSign_koszulSign⟩)
  have hψ : quasiIso (S.capHom hκ hd h') := fun t => by
    obtain ⟨r, hr, hr'⟩ := h t
    have e : (S.capHom hκ hd h').app t = r ∘ₗ koszulSign R k _ _ :=
      LinearMap.ext fun z => Subtype.ext (hr _).symm
    have e' : (S.leftModule a k).d t = koszul R k • (shiftFunctor (S.part t).functor k).d a :=
      LinearMap.ext fun z => by
        rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_smul, koszul_self, one_smul]
    rw [e, e']
    exact hs.comp (isHomologyIso_smul hr' k)
  let E := LinearEquiv.ofBijective _ (bijective_standingComp (k := 0) D hf a c b')
  let T := LinearEquiv.ofBijective _ (S.bijective_totalComp (a := a) (k := k) D hf b')
  have hT (w) : (T (coendMapRight (homFunctor f b') (S.capHom hκ hd h') w)).1 =
      koszulSign R k _ _ (E w) ≫ tensorHom κ (𝟙 b') := by
    refine LinearMap.congr_fun (coend_hom_ext (f := (S.total a b').subtype ∘ₗ T.toLinearMap ∘ₗ
      coendMapRight (homFunctor f b') (S.capHom hκ hd h'))
      (g := Linear.rightComp R _ (tensorHom κ (𝟙 b')) ∘ₗ koszulSign R k _ _ ∘ₗ E.toLinearMap)
      fun t _ y _ z => ?_) w
    have h₁ := S.coe_totalComp_coendClass b' y ((S.capHom hκ hd h').app t z)
    have h₂ := standingComp_coendClass (k := 0) f (f.obj a) c b' y z
    have h₃ := koszulSign_comp (k := k) hκ z y
    refine (congrArg (fun w => (T w).1) (coendMapRight_coendClass (S.capHom hκ hd h') t y z)).trans
      (h₁.trans (h₃.symm.trans ?_))
    rw [← h₂]
    rfl
  refine ⟨((T.toLinearMap ∘ₗ coendMapRight (homFunctor f b') (S.capHom hκ hd h')) ∘ₗ
    E.symm.toLinearMap) ∘ₗ koszulSign R k _ _,
    koszul R k • (T.toLinearMap ∘ₗ coendD _ _ ∘ₗ T.symm.toLinearMap), fun z => ?_, fun z => ?_, ?_⟩
  · refine (hT _).trans ?_
    simp [koszulSign_koszulSign]
  · obtain ⟨w, rfl⟩ := T.surjective z
    have := S.d_totalComp b' w
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, Submodule.coe_smul]
    exact congrArg _ this.symm
  · refine hs.comp (isHomologyIso_smul ?_ k)
    refine (IsHomologyIso.of_bijective ?_ E.symm.bijective).comp
      (((F b').isHomologyIso_coendMapRight hψ).comp (.of_bijective ?_ T.bijective))
    · refine LinearMap.ext fun z => ?_
      obtain ⟨w, rfl⟩ := E.surjective z
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, E.symm_apply_apply,
        LinearEquiv.symm_apply_eq]
      exact d_standingComp f (f.obj a) c b' w
    · exact LinearMap.ext fun w => by simp

end Bijective

end StandingSummand

end ChainFactorization.AnnulusFreeness
