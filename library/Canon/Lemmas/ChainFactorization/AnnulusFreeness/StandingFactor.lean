/-
Morphisms to a tensor product from the presentation of one factor.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.Exactness
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.PresentationNormalForm

/-!
# Standing factors

Let `f : A → B` be a full monoidal dg functor whose functors `a ↦ B(f a, b)` have presentations
that split along tensor products.  Then the morphisms from `f a` to `b ⊗ b'` are the tensor product
over `A` of the functors `B(f -, b')` and `B(f a, b ⊗ f -)`.

## Main definitions

* `ChainFactorization.AnnulusFreeness.standing`: the left module `t ↦ B(x, b ⊗ f t)`.
* `ChainFactorization.AnnulusFreeness.standingComp`: composition.

## Main results

* `ChainFactorization.AnnulusFreeness.bijective_standingComp`.
-/

universe u

noncomputable section

namespace ChainFactorization.AnnulusFreeness

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory DerivedExtension
open scoped TensorProduct DirectSum Classical

variable {R : Type u} [CommRing R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u} [Category.{u} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]

/-- `b ⊗ -` is functorial. -/
theorem tensorHom_id_comp {b x y z : B} (φ : x ⟶ y) (ψ : y ⟶ z) :
    tensorHom (𝟙 b) φ ≫ tensorHom (𝟙 b) ψ = tensorHom (𝟙 b) (φ ≫ ψ) := by
  refine DirectSum.Decomposition.inductionOn (homDeg y z) ?_ (fun {q} ψ => ?_)
    (fun a a' h h' => ?_) ψ
  · simp
  · rw [tensorHom_comp _ _ (id_mem b) ψ.2, zero_mul, Int.negOnePow_zero, one_smul, Category.id_comp]
  · rw [map_add, Preadditive.comp_add, h, h', Preadditive.comp_add, map_add]

/-- Composition in the first factor. -/
theorem tensorHom_comp_tensorHom_id {b b' x y z : B} (φ : x ⟶ y) (ψ : y ⟶ z) (g : b ⟶ b') :
    tensorHom φ g ≫ tensorHom ψ (𝟙 b') = tensorHom (φ ≫ ψ) g := by
  refine DirectSum.Decomposition.inductionOn (homDeg x y) ?_ (fun {q} φ => ?_)
    (fun a a' h h' => ?_) φ
  · simp
  · rw [tensorHom_comp _ _ φ.2 (id_mem b'), mul_zero, Int.negOnePow_zero, one_smul,
      Category.comp_id]
  · simp only [map_add, LinearMap.add_apply, Preadditive.add_comp, h, h']

/-- `b ⊗ -` commutes with the differential. -/
theorem d_tensorHom_id {b x y : B} (φ : x ⟶ y) :
    d _ _ (tensorHom (𝟙 b) φ) = tensorHom (𝟙 b) (d _ _ φ) := by
  rw [d_tensorHom _ (id_mem b), show d b b (𝟙 b) = 0 from (closed B).id_mem b, map_zero,
    LinearMap.zero_apply, zero_add, Int.negOnePow_zero, one_smul]

theorem tensorHom_id_mem {b x y : B} {φ : x ⟶ y} {p : ℤ} (hφ : φ ∈ homDeg x y p) :
    tensorHom (𝟙 b) φ ∈ homDeg (tensorObj b x) (tensorObj b y) p := by
  simpa using tensorHom_mem (id_mem b) hφ

variable (f : DGSymmetricMonoidalFunctor R A B) {k : ℤ}

/-- The left module `a ↦ B(x, b ⊗ f a)`, with degrees raised by `k` and the zero pairing. -/
@[reducible]
def standing (x b : B) (k : ℤ) : LeftModule.{u, u, u, u} R A where
  obj a := (GComplex.hom x (tensorObj b (f.obj a))).carrier
  deg a := (GComplex.shift (GComplex.hom x (tensorObj b (f.obj a))) k).deg
  decomposition a := (GComplex.shift (GComplex.hom x (tensorObj b (f.obj a))) k).decomposition
  d a := ChainDGCategory.d x _
  d_mem {a _ _} h := (GComplex.shift (GComplex.hom x (tensorObj b (f.obj a))) k).d_mem h
  d_d := ChainDGCategory.d_d
  act {a a'} := (Linear.comp x (tensorObj b (f.obj a)) (tensorObj b (f.obj a'))).flip ∘ₗ
    tensorHom (𝟙 b) ∘ₗ mapLinear f a a'
  act_mem {a a' p q φ y} hφ hy := by
    show _ ∈ homDeg _ _ (q + p - k)
    rw [add_sub_right_comm]
    exact comp_mem hy (tensorHom_id_mem (f.map_mem hφ))
  d_act {a a' p φ} y hφ := by
    show d _ _ (y ≫ tensorHom (𝟙 b) (f.map φ)) = y ≫ tensorHom (𝟙 b) (f.map (d a a' φ)) +
      p.negOnePow • (d _ _ y ≫ tensorHom (𝟙 b) (f.map φ))
    rw [d_comp _ (tensorHom_id_mem (f.map_mem hφ)), d_tensorHom_id, f.map_d]
  act_id {a} x := by
    show x ≫ tensorHom (𝟙 b) (f.map (𝟙 a)) = x
    rw [f.map_id, tensorHom_id, Category.comp_id]
  act_comp φ ψ x := by
    show x ≫ tensorHom (𝟙 b) (f.map (φ ≫ ψ)) =
      (x ≫ tensorHom (𝟙 b) (f.map φ)) ≫ tensorHom (𝟙 b) (f.map ψ)
    rw [f.map_comp, Category.assoc, tensorHom_id_comp]
  μ _ _ := 0
  μ_mem _ _ := zero_mem _
  d_μ _ _ := by simp
  μ_act _ _ _ _ _ := by simp
  μ_assoc _ _ _ := by simp
  μ_braiding _ _ := by simp

/-- Composition of a morphism to `b ⊗ f a` with one from `f a`. -/
def standingPair (x b b' : B) (a : A) :
    (f.obj a ⟶ b') →ₗ[R] (x ⟶ tensorObj b (f.obj a)) →ₗ[R] (x ⟶ tensorObj b b') :=
  (Linear.comp x (tensorObj b (f.obj a)) (tensorObj b b')).flip ∘ₗ tensorHom (𝟙 b)

theorem standingPair_apply (x b b' : B) (a : A) (y : f.obj a ⟶ b') (z : x ⟶ tensorObj b (f.obj a)) :
    standingPair f x b b' a y z = z ≫ tensorHom (𝟙 b) y := rfl

theorem standingPair_balanced (x b b' : B) {a a' : A} (φ : a ⟶ a') (y : f.obj a' ⟶ b')
    (z : x ⟶ tensorObj b (f.obj a)) :
    standingPair f x b b' a (f.map φ ≫ y) z =
      standingPair f x b b' a' y (z ≫ tensorHom (𝟙 b) (f.map φ)) := by
  rw [standingPair_apply, standingPair_apply, Category.assoc, tensorHom_id_comp]

/-- Composition, from the tensor product with `a ↦ B(f a, b')`. -/
def standingComp (x b b' : B) (k : ℤ) :
    coendModule (homFunctor f b') (standing f x b k) →ₗ[R] (x ⟶ tensorObj b b') :=
  coendDesc (P := homFunctor f b') (N := standing f x b k) (standingPair f x b b')
    (standingPair_balanced f x b b')

theorem standingComp_coendClass (x b b' : B) {a : A} (y : f.obj a ⟶ b')
    (z : x ⟶ tensorObj b (f.obj a)) :
    standingComp f x b b' k (coendClass (homFunctor f b') (standing f x b k) a y z) =
      z ≫ tensorHom (𝟙 b) y :=
  coendDesc_coendClass (P := homFunctor f b') (N := standing f x b k) (standingPair f x b b')
    (standingPair_balanced f x b b') a y z

theorem d_standingComp (x b b' : B) (z : coendModule (homFunctor f b') (standing f x b k)) :
    d _ _ (standingComp f x b b' k z) =
      standingComp f x b b' k (coendD (homFunctor f b') (standing f x b k) z) := by
  refine LinearMap.congr_fun (coend_hom_ext (f := d _ _ ∘ₗ standingComp f x b b' k)
    (g := standingComp f x b b' k ∘ₗ coendD (homFunctor f b') (standing f x b k))
    fun a p y hy z => ?_) z
  rw [LinearMap.comp_apply, LinearMap.comp_apply, coendD_coendClass _ _ hy, map_add,
    map_negOnePow_smul]
  refine (congrArg _ (standingComp_coendClass f x b b' y z)).trans ?_
  rw [d_comp _ (tensorHom_id_mem hy), d_tensorHom_id]
  exact congrArg₂ (fun u v => u + p.negOnePow • v) (standingComp_coendClass f x b b' _ z).symm
    (standingComp_coendClass f x b b' y _).symm

section Bijective

variable {f} {F : ∀ b : B, FreePresentation (homFunctor f b)} {s : Splitting f}
  (D : PairingData F s)

/-- The generators of a tensor product, from those of the factors. -/
theorem PairingData.gen_pair_eq {b b' : B} (i : (F b).Index) (i' : (F b').Index) :
    (F _).gen (D.pair b b' (i, i')) =
      f.map (D.relabel i i').inv ≫ s.ν _ _ ≫ tensorHom ((F b).gen i) ((F b').gen i') := by
  rw [D.gen_pair, ← Category.assoc, ← f.map_comp, Iso.inv_hom_id, f.map_id, Category.id_comp]

/-- The morphism to `b ⊗ f t` given by a generator of `b`. -/
def standingGen {b : B} (a t : A) (i : (F b).Index) :
    (a ⟶ tensorObj ((F b).target i) t) →ₗ[R] (f.obj a ⟶ tensorObj b (f.obj t)) :=
  Linear.rightComp R _ (s.ν _ _ ≫ tensorHom ((F b).gen i) (𝟙 (f.obj t))) ∘ₗ mapLinear f _ _

theorem standingGen_apply {b : B} {a t : A} (i : (F b).Index)
    (φ : a ⟶ tensorObj ((F b).target i) t) :
    standingGen (s := s) a t i φ = f.map φ ≫ s.ν _ _ ≫ tensorHom ((F b).gen i) (𝟙 (f.obj t)) :=
  rfl

include D in
/-- For a full functor, the generators of `b` generate the morphisms to `b ⊗ f t`. -/
theorem iSup_range_standingGen
    (hf : ∀ a a' : A, Function.Surjective (f.map : (a ⟶ a') → (f.obj a ⟶ f.obj a')))
    (b : B) (a t : A) :
    ⨆ i : (F b).Index, LinearMap.range (standingGen (s := s) a t i) = ⊤ := by
  refine top_le_iff.1 (((F (tensorObj b (f.obj t))).span_gen a).trans (iSup_le fun i => ?_))
  obtain ⟨⟨j, k⟩, rfl⟩ := (D.pair b (f.obj t)).surjective i
  rintro _ ⟨φ, rfl⟩
  obtain ⟨g, hg⟩ := hf _ _ ((F (f.obj t)).gen k)
  refine le_iSup (fun i : (F b).Index => LinearMap.range (standingGen (s := s) a t i)) j
    ⟨φ ≫ (D.relabel j k).inv ≫ tensorHom (𝟙 _) g, ?_⟩
  show _ = f.map φ ≫ (F _).gen (D.pair b (f.obj t) (j, k))
  have e : tensorHom (𝟙 (f.obj ((F b).target j))) (f.map g) ≫
      tensorHom ((F b).gen j) (𝟙 (f.obj t)) = tensorHom ((F b).gen j) ((F (f.obj t)).gen k) := by
    rw [tensorHom_comp _ _ (id_mem _) (id_mem _), mul_zero, Int.negOnePow_zero, one_smul,
      Category.id_comp, Category.comp_id, hg]
  rw [standingGen_apply, D.gen_pair_eq, ← e, f.map_comp, f.map_comp, Category.assoc,
    Category.assoc]
  congr 2
  rw [← Category.assoc, ← s.natural, f.map_id, Category.assoc]

/-- Composing a generator of `b` with one of `b'` gives that of the pair, up to sign. -/
theorem standingGen_comp {b b' : B} {a : A} (i : (F b).Index) (i' : (F b').Index)
    (φ : a ⟶ tensorObj ((F b).target i) ((F b').target i')) :
    standingGen (s := s) a _ i φ ≫ tensorHom (𝟙 b) ((F b').gen i') =
      ((F b).degree i * (F b').degree i').negOnePow •
        (f.map (φ ≫ (D.relabel i i').hom) ≫ (F _).gen (D.pair b b' (i, i'))) := by
  rw [standingGen_apply, Category.assoc, Category.assoc, tensorHom_comp _ _ ((F b).gen_mem i)
    ((F b').gen_mem i'), Category.id_comp, Category.comp_id, f.map_comp, Category.assoc,
    ← D.gen_pair]
  simp only [GComplex.negOnePow_smul (R := R), Linear.comp_smul]

/-- The idempotents of units kill the generators. -/
theorem map_unitIdem_gen {b : B} (i : (F b).Index) (j : Fin ((F b).numUnits i)) :
    f.map (unitIdem F i j) ≫ (F b).gen i = 0 := by
  have h : f.map ((F b).unit i j) ≫ (F b).gen i = 0 := (F b).act_unit i j
  rw [unitIdem, f.map_comp, Category.assoc, h, Limits.comp_zero]

theorem standingGen_comp_left {b : B} {a t : A} (i : (F b).Index)
    (φ : a ⟶ tensorObj ((F b).target i) t) (e : (F b).target i ⟶ (F b).target i) :
    standingGen (s := s) a t i (φ ≫ tensorHom e (𝟙 t)) =
      f.map φ ≫ s.ν _ _ ≫ tensorHom (f.map e ≫ (F b).gen i) (𝟙 (f.obj t)) := by
  rw [standingGen_apply, f.map_comp, Category.assoc, ← tensorHom_comp_tensorHom_id,
    ← Category.assoc (f.map (tensorHom _ _)), ← s.natural, f.map_id t, Category.assoc]

theorem standingGen_comp_right {b : B} {a t t' : A} (i : (F b).Index)
    (φ : a ⟶ tensorObj ((F b).target i) t) {e : t ⟶ t'} (he : e ∈ homDeg t t' 0) :
    standingGen (s := s) a t' i (φ ≫ tensorHom (𝟙 _) e) =
      standingGen (s := s) a t i φ ≫ tensorHom (𝟙 b) (f.map e) := by
  rw [standingGen_apply, standingGen_apply, f.map_comp, Category.assoc, Category.assoc,
    Category.assoc, tensorHom_comp _ _ ((F b).gen_mem i) (f.map_mem he), mul_zero,
    Int.negOnePow_zero, one_smul, ← Category.assoc (f.map (tensorHom _ _)), ← s.natural, f.map_id,
    Category.assoc, tensorHom_comp_tensorHom_id]
  simp only [Category.comp_id, Category.id_comp]

/-- What comes from the units of a pair is zero in the tensor product. -/
theorem coendClass_standingGen_eq_zero {b b' : B} {a : A} (i : (F b).Index) (i' : (F b').Index)
    {φ : a ⟶ tensorObj ((F b).target i) ((F b').target i')}
    (h : φ ≫ (D.relabel i i').hom ∈
      ⨆ j, LinearMap.range (Linear.rightComp R a ((F _).unit (D.pair b b' (i, i')) j))) :
    coendClass (homFunctor f b') (standing f (f.obj a) b k) _ ((F b').gen i')
      (standingGen (s := s) a _ i φ) = 0 := by
  let T : (a ⟶ (F _).target (D.pair b b' (i, i'))) →ₗ[R]
      coendModule (homFunctor f b') (standing f (f.obj a) b k) :=
    coendClass (homFunctor f b') (standing f (f.obj a) b k) _ ((F b').gen i') ∘ₗ
      standingGen (s := s) a _ i ∘ₗ Linear.rightComp R a (D.relabel i i').inv
  have hT : ∀ x, T x = coendClass (homFunctor f b') (standing f (f.obj a) b k) _ ((F b').gen i')
      (standingGen (s := s) a _ i (x ≫ (D.relabel i i').inv)) := fun _ => rfl
  suffices h' : ⨆ j, LinearMap.range (Linear.rightComp R a
      ((F _).unit (D.pair b b' (i, i')) j)) ≤ LinearMap.ker T by
    have := h' h
    rwa [LinearMap.mem_ker, hT, Category.assoc, Iso.hom_inv_id, Category.comp_id] at this
  refine iSup_le fun j => ?_
  rintro _ ⟨ψ, rfl⟩
  rw [LinearMap.mem_ker, hT, Linear.rightComp_apply]
  have hj := List.mem_finRange j
  rw [← D.unitIndex_finRange i i'] at hj
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 hj
  have e : (ψ ≫ (F _).unit (D.pair b b' (i, i')) (D.unitIndex i i' u)) ≫ (D.relabel i i').inv =
      ((ψ ≫ (F _).unit (D.pair b b' (i, i')) (D.unitIndex i i' u)) ≫ (D.relabel i i').inv) ≫
        Sum.elim (fun j => tensorHom (unitIdem F i j) (𝟙 ((F b').target i')))
        (fun j => tensorHom (𝟙 ((F b).target i)) (unitIdem F i' j)) u := by
    rw [Category.assoc, Category.assoc, Category.assoc]
    congr 1
    rw [← cancel_mono (D.relabel i i').hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [D.unit_pair i i' u, Iso.inv_hom_id_assoc, unitIdem, ← Category.assoc, (F _).unit_merge,
      Category.id_comp]
  rw [e]
  rcases u with l | l
  · rw [Sum.elim_inl, standingGen_comp_left, map_unitIdem_gen, map_zero, LinearMap.zero_apply,
      Limits.comp_zero, Limits.comp_zero, map_zero]
  · rw [Sum.elim_inr, standingGen_comp_right _ _ (closedDegZero_unitIdem F i' l).1]
    refine (coendClass_act (homFunctor f b') (standing f (f.obj a) b k) (unitIdem F i' l)
      ((F b').gen i') _).symm.trans ?_
    rw [show (homFunctor f b').act (unitIdem F i' l) ((F b').gen i') = 0 from
      map_unitIdem_gen i' l, map_zero, LinearMap.zero_apply]

variable (F s) in
/-- The elements of the tensor product given by a pair of generators. -/
def standingTerm (k : ℤ) (a : A) (b b' : B) (p : (F b).Index × (F b').Index) :
    (a ⟶ tensorObj ((F b).target p.1) ((F b').target p.2)) →ₗ[R]
      coendModule (homFunctor f b') (standing f (f.obj a) b k) :=
  coendClass (homFunctor f b') (standing f (f.obj a) b k) _ ((F b').gen p.2) ∘ₗ
    standingGen (s := s) a _ p.1

variable (F s) in
/-- The elements of the tensor product given by pairs of generators. -/
def standingSum (k : ℤ) (a : A) (b b' : B) :
    (⨁ p : (F b).Index × (F b').Index, a ⟶ tensorObj ((F b).target p.1) ((F b').target p.2)) →ₗ[R]
      coendModule (homFunctor f b') (standing f (f.obj a) b k) :=
  DirectSum.toModule R _ _ (standingTerm F s k a b b')

theorem standingSum_lof (a : A) (b b' : B) (p : (F b).Index × (F b').Index)
    (φ : a ⟶ tensorObj ((F b).target p.1) ((F b').target p.2)) :
    standingSum F s k a b b' (DirectSum.lof R _ _ p φ) = standingTerm F s k a b b' p φ := by
  rw [standingSum, DirectSum.toModule_lof]

include D in
theorem standingSum_surjective
    (hf : ∀ a a' : A, Function.Surjective (f.map : (a ⟶ a') → (f.obj a ⟶ f.obj a')))
    (a : A) (b b' : B) : Function.Surjective (standingSum F s k a b b') := by
  intro z
  obtain ⟨w, rfl⟩ := ((F b').coendEquiv (standing f (f.obj a) b k)).symm.surjective z
  refine LinearMap.mem_range.1 ?_
  induction w using DirectSum.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add w w' hw hw' => rw [map_add]; exact add_mem hw hw'
  | of i' q =>
    obtain ⟨y, rfl⟩ : ∃ y, (F b').pieceMk (standing f (f.obj a) b k) i' y = q :=
      Submodule.mkQ_surjective _ q
    have e : ((F b').coendEquiv (standing f (f.obj a) b k)).symm (DirectSum.of _ i'
        ((F b').pieceMk (standing f (f.obj a) b k) i' y)) =
        coendClass (homFunctor f b') (standing f (f.obj a) b k) _ ((F b').gen i') y :=
      (F b').ofSum_lof _ i' y
    rw [e]
    have hy : y ∈ ⨆ i : (F b).Index, LinearMap.range (standingGen (s := s) a
        ((F b').target i') i) := by
      rw [iSup_range_standingGen D hf]
      exact Submodule.mem_top
    refine (iSup_le fun i => ?_ : (⨆ i : (F b).Index, LinearMap.range (standingGen (s := s) a
        ((F b').target i') i)) ≤ (LinearMap.range (standingSum F s k a b b')).comap
          (coendClass (homFunctor f b') (standing f (f.obj a) b k) _ ((F b').gen i'))) hy
    rintro _ ⟨φ, rfl⟩
    exact ⟨_, standingSum_lof a b b' (i, i') φ⟩

/-- The same morphisms, signed as in `standingGen_comp`, to the generators of the tensor product. -/
def PairingData.pairSum (a : A) (b b' : B) :
    (⨁ p : (F b).Index × (F b').Index, a ⟶ tensorObj ((F b).target p.1) ((F b').target p.2)) →ₗ[R]
      ⨁ i, a ⟶ (F (tensorObj b b')).target i :=
  DirectSum.toModule R _ _ fun p =>
    DirectSum.lof R _ (fun i => a ⟶ (F (tensorObj b b')).target i) (D.pair b b' (p.1, p.2)) ∘ₗ
      (((((F b).degree p.1 * (F b').degree p.2).negOnePow : ℤ) : R) •
        Linear.rightComp R a (D.relabel p.1 p.2).hom)

theorem PairingData.pairSum_lof (a : A) (b b' : B) (p : (F b).Index × (F b').Index)
    (φ : a ⟶ tensorObj ((F b).target p.1) ((F b').target p.2)) :
    D.pairSum a b b' (DirectSum.lof R _ _ p φ) =
      DirectSum.lof R _ (fun i => a ⟶ (F (tensorObj b b')).target i) (D.pair b b' (p.1, p.2))
        (((((F b).degree p.1 * (F b').degree p.2).negOnePow : ℤ) : R) •
          (φ ≫ (D.relabel p.1 p.2).hom)) := by
  rw [pairSum, DirectSum.toModule_lof]
  rfl

theorem PairingData.pairSum_apply (a : A) (b b' : B) (w : ⨁ p : (F b).Index × (F b').Index,
    a ⟶ tensorObj ((F b).target p.1) ((F b').target p.2)) (p : (F b).Index × (F b').Index) :
    D.pairSum a b b' w (D.pair b b' (p.1, p.2)) =
      ((((F b).degree p.1 * (F b').degree p.2).negOnePow : ℤ) : R) •
        (w p ≫ (D.relabel p.1 p.2).hom) := by
  induction w using DirectSum.induction_on with
  | zero => simp
  | add w w' hw hw' =>
    simp only [map_add, DirectSum.add_apply, Preadditive.add_comp, smul_add, hw, hw']
  | of q φ =>
    rw [← DirectSum.lof_eq_of R, pairSum_lof, DirectSum.lof_eq_of, DirectSum.lof_eq_of]
    obtain rfl | h := eq_or_ne p q
    · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ h, DirectSum.of_eq_of_ne _ _ _ ((D.pair b b').injective.ne h)]
      simp

theorem PairingData.eval_pairSum (a : A) (b b' : B) (w : ⨁ p : (F b).Index × (F b').Index,
    a ⟶ tensorObj ((F b).target p.1) ((F b').target p.2)) :
    (F (tensorObj b b')).eval a (D.pairSum a b b' w) =
      standingComp f (f.obj a) b b' k (standingSum F s k a b b' w) := by
  induction w using DirectSum.induction_on with
  | zero => simp
  | add w w' hw hw' => simp only [map_add, hw, hw']
  | of p φ =>
    rw [← DirectSum.lof_eq_of R, pairSum_lof, FreePresentation.eval_lof, standingSum_lof]
    refine Eq.trans ?_ (standingComp_coendClass f (f.obj a) b b' ((F b').gen p.2)
      (standingGen (s := s) a _ p.1 φ)).symm
    rw [standingGen_comp D, map_smul, LinearMap.smul_apply, GComplex.negOnePow_smul (R := R)]
    rfl

include D in
/-- **Morphisms to `b ⊗ b'` are glued from morphisms to `b ⊗ f t` and from `f t` to `b'`.** -/
theorem bijective_standingComp
    (hf : ∀ a a' : A, Function.Surjective (f.map : (a ⟶ a') → (f.obj a ⟶ f.obj a')))
    (a : A) (b b' : B) : Function.Bijective (standingComp f (f.obj a) b b' k) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun x => ?_⟩
  · obtain ⟨w, rfl⟩ := standingSum_surjective D hf a b b' z
    rw [← D.eval_pairSum] at hz
    have h := (F (tensorObj b b')).relations a _ hz
    rw [← DirectSum.sum_support_of w, map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← DirectSum.lof_eq_of R, standingSum_lof]
    refine coendClass_standingGen_eq_zero D p.1 p.2 ?_
    have hp := h (D.pair b b' (p.1, p.2))
    rw [D.pairSum_apply] at hp
    have := Submodule.smul_mem _
      ((((F b).degree p.1 * (F b').degree p.2).negOnePow : ℤ) : R) hp
    rwa [smul_smul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one, one_smul] at this
  · refine LinearMap.mem_range.1 (((F (tensorObj b b')).span_gen a).trans
      (iSup_le fun i => ?_) (Submodule.mem_top (x := x)))
    obtain ⟨⟨j, j'⟩, rfl⟩ := (D.pair b b').surjective i
    rintro _ ⟨φ, rfl⟩
    refine ⟨((F b).degree j * (F b').degree j').negOnePow •
      coendClass (homFunctor f b') (standing f (f.obj a) b k) _ ((F b').gen j')
        (standingGen (s := s) a _ j (φ ≫ (D.relabel j j').inv)), ?_⟩
    rw [map_negOnePow_smul, standingComp_coendClass, standingGen_comp D, smul_smul,
      Int.units_mul_self, one_smul, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl

end Bijective

end ChainFactorization.AnnulusFreeness
