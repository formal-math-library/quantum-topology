import Canon.Bridge.Proofs.TensorCat.TC.Universe.Kan.HomotopyFiber
import Canon.Other.Proofs.Lemmas.HigherCategory.PathSpace
import Canon.Bridge.Proofs.TensorCat.TC.Universe.WeakEquivalence.BaseChange

/-!
# Invariance of homotopy pullback squares

The homotopy fibre product is the pullback of the fibration of paths over pairs of their ends.
It follows that weakly equivalent cospans of Kan complexes have weakly equivalent homotopy fibre
products, and that a square weakly equivalent to a homotopy pullback square is one.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HomotopicalAlgebra Limits
open SSet.modelCategoryQuillen

universe u

namespace Canon

variable {W X Y Z W' X' Y' Z' : SSet.{u}}

/-- A product of Kan complexes is a Kan complex. -/
theorem kanComplex_tensor [SSet.KanComplex X] [SSet.KanComplex Y] : SSet.KanComplex (X ⊗ Y) := by
  rw [SSet.KanComplex.iff]
  intro m i φ hφ
  obtain ⟨a, ha⟩ := exists_horn_extension i (hφ.desc ≫ fst X Y)
  obtain ⟨b, hb⟩ := exists_horn_extension i (hφ.desc ≫ snd X Y)
  have e : Λ[m + 1, i].ι ≫ lift a b = hφ.desc := by
    rw [comp_lift, ha, hb]
    exact CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)
  exact ⟨lift a b, fun j hj ↦ by rw [← SSet.horn.ι_ι_assoc i j hj, e, hφ.ι_desc]⟩

/-- A product of weak equivalences is a weak equivalence. -/
theorem IsWeakEquivalence.tensorHom {a : X ⟶ X'} {b : Y ⟶ Y'} (ha : IsWeakEquivalence a)
    (hb : IsWeakEquivalence b) : IsWeakEquivalence (a ⊗ₘ b) := by
  rw [tensorHom_def]
  exact (ha.whiskerRight Y).comp (hb.whiskerLeft X')

section

variable [SSet.KanComplex Z] [SSet.KanComplex Z'] {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'}
  {g' : Y' ⟶ Z'}

/-- The map of homotopy fibre products induced by a map of cospans. -/
noncomputable def hofibMap {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'} (w₁ : f ≫ c = a ≫ f')
    (w₂ : g ≫ c = b ≫ g') : hofib f g ⟶ hofib f' g' :=
  toFiberProduct (hofibSource f g ≫ a) (hofibTarget f g ≫ b) (hofibEval f g ≫ c)
    (by rw [← Category.assoc, ι₀_hofibEval, Category.assoc, w₁, Category.assoc])
    (by rw [← Category.assoc, ι₁_hofibEval, Category.assoc, w₂, Category.assoc])

/-- The family of paths of the image of a point is the image of its family of paths. -/
theorem hofibMap_path {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'} (w₁ : f ≫ c = a ≫ f')
    (w₂ : g ≫ c = b ≫ g') {l : SimplexCategoryᵒᵖ} (s : (hofib f g).obj l) :
    ((hofibMap w₁ w₂).app l s).path = s.path ≫ c := by
  change SSet.yonedaEquiv.symm s ▷ Δ[1] ≫ hofibEval f g ≫ c = _
  rw [← Category.assoc, whiskerRight_hofibEval]

variable (Z) in
/-- The two ends of a path. -/
noncomputable def hofibEnds : hofib (𝟙 Z) (𝟙 Z) ⟶ Z ⊗ Z :=
  lift (hofibSource _ _) (hofibTarget _ _)

/-- The map to both ends is a Kan fibration on paths. -/
theorem fibration_hofibEnds : Fibration (hofibEnds Z) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨m, ⟨i⟩⟩ := hj
  refine ⟨fun {u v} w ↦ ?_⟩
  have w₀ : u ≫ hofibSource _ _ = Λ[m + 1, i].ι ≫ v ≫ fst Z Z := by
    have := w.w =≫ fst Z Z
    simpa only [hofibEnds, Category.assoc, lift_fst] using this
  have w₁ : u ≫ hofibTarget _ _ = Λ[m + 1, i].ι ≫ v ≫ snd Z Z := by
    have := w.w =≫ snd Z Z
    simpa only [hofibEnds, Category.assoc, lift_snd] using this
  obtain ⟨G, e₀, e₁, hG⟩ := exists_path_extension i (v ≫ fst Z Z) (v ≫ snd Z Z)
    (u ▷ Δ[1] ≫ hofibEval _ _)
    (by rw [SSet.ι₀_comp_assoc, ι₀_hofibEval, ← w₀, Category.comp_id])
    (by rw [SSet.ι₁_comp_assoc, ι₁_hofibEval, ← w₁, Category.comp_id])
  refine CommSq.HasLift.mk' ⟨toFiberProduct (v ≫ fst Z Z) (v ≫ snd Z Z) G
    (e₀.trans (Category.comp_id _).symm) (e₁.trans (Category.comp_id _).symm), ?_, ?_⟩
  · refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_
    refine HomotopyFiberProductSimplex.ext ?_ ?_ ?_
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app w₀ l) y).symm
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app w₁ l) y).symm
    · refine Eq.trans ?_ (whiskerRight_hofibEval _ _ (u.app l y))
      change SSet.yonedaEquiv.symm (Λ[m + 1, i].ι.app l y) ▷ Δ[1] ≫ G = _
      rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, comp_whiskerRight,
        comp_whiskerRight, Category.assoc, Category.assoc, hG]
  · exact CartesianMonoidalCategory.hom_ext _ _ (by simp only [hofibEnds, Category.assoc, lift_fst]; rfl)
      (by simp only [hofibEnds, Category.assoc, lift_snd]; rfl)

/-- A homotopy fibre product maps to the paths of its base. -/
noncomputable def hofibPaths (f : X ⟶ Z) (g : Y ⟶ Z) : hofib f g ⟶ hofib (𝟙 Z) (𝟙 Z) :=
  toFiberProduct (hofibSource f g ≫ f) (hofibTarget f g ≫ g) (hofibEval f g)
    ((ι₀_hofibEval f g).trans (Category.comp_id _).symm)
    ((ι₁_hofibEval f g).trans (Category.comp_id _).symm)

/-- The homotopy fibre product is the pullback of the fibration of paths. -/
theorem isPullback_hofib (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback (hofibPaths f g) (lift (hofibSource f g) (hofibTarget f g)) (hofibEnds Z)
      (f ⊗ₘ g) := by
  refine IsPullback.of_forall_isPullback_app fun l ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · ext s
    rfl
  · rintro s t ⟨h, h'⟩
    refine HomotopyFiberProductSimplex.ext (congrArg Prod.fst h') (congrArg Prod.snd h') ?_
    refine (whiskerRight_hofibEval f g s).symm.trans (Eq.trans ?_ (whiskerRight_hofibEval f g t))
    exact congrArg HomotopyFiberProductSimplex.path h
  · intro γ x h
    refine ⟨⟨x.1, x.2, γ.path, γ.path_zero.trans (congrArg SSet.yonedaEquiv.symm ?_),
      γ.path_one.trans (congrArg SSet.yonedaEquiv.symm ?_)⟩, ?_, rfl⟩
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
    · refine HomotopyFiberProductSimplex.ext (congrArg Prod.fst h).symm
        (congrArg Prod.snd h).symm ?_
      exact whiskerRight_hofibEval f g _

/-- A weak equivalence of Kan complexes induces one on paths. -/
theorem isWeakEquivalence_hofibMap_id {c : Z ⟶ Z'} (hc : IsWeakEquivalence c)
    (w : 𝟙 Z ≫ c = c ≫ 𝟙 Z') : IsWeakEquivalence (hofibMap w w) := by
  have hZ : IsWeakEquivalence (homotopyFiberProduct.lift (𝟙 Z) (𝟙 Z) rfl) :=
    isHomotopyPullback_id Z rfl
  have hZ' : IsWeakEquivalence (homotopyFiberProduct.lift (𝟙 Z') (𝟙 Z') rfl) :=
    isHomotopyPullback_id Z' rfl
  refine (IsWeakEquivalence.comp_iff_right hZ).1 ?_
  have e : homotopyFiberProduct.lift (𝟙 Z) (𝟙 Z) rfl ≫ hofibMap w w =
      c ≫ homotopyFiberProduct.lift (𝟙 Z') (𝟙 Z') rfl := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      HomotopyFiberProductSimplex.ext ?_ ?_ ?_
    · rfl
    · rfl
    refine (hofibMap_path w w _).trans ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ?_))
    exact SSet.yonedaEquiv_symm_comp _ _
  rw [e]
  exact hc.comp hZ'

variable [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex X'] [SSet.KanComplex Y']

/-- Weakly equivalent cospans of Kan complexes have weakly equivalent homotopy fibre products. -/
theorem isWeakEquivalence_hofibMap {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'}
    (w₁ : f ≫ c = a ≫ f') (w₂ : g ≫ c = b ≫ g') (ha : IsWeakEquivalence a)
    (hb : IsWeakEquivalence b) (hc : IsWeakEquivalence c) :
    IsWeakEquivalence (hofibMap w₁ w₂) := by
  have : SSet.KanComplex (X ⊗ Y) := kanComplex_tensor
  have : SSet.KanComplex (X' ⊗ Y') := kanComplex_tensor
  have : SSet.KanComplex (Z ⊗ Z) := kanComplex_tensor
  have : SSet.KanComplex (Z' ⊗ Z') := kanComplex_tensor
  have : Fibration (hofibEnds Z) := fibration_hofibEnds
  have : Fibration (hofibEnds Z') := fibration_hofibEnds
  have w : 𝟙 Z ≫ c = c ≫ 𝟙 Z' := by rw [Category.id_comp, Category.comp_id]
  have wE : hofibEnds Z ≫ (c ⊗ₘ c) = hofibMap w w ≫ hofibEnds Z' :=
    SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  have wP : (f ⊗ₘ g) ≫ (c ⊗ₘ c) = (a ⊗ₘ b) ≫ (f' ⊗ₘ g') := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, w₁, w₂]
  have h := IsWeakEquivalence.pullback_map wE wP (isWeakEquivalence_hofibMap_id hc w)
    (ha.tensorHom hb) (hc.tensorHom hc)
  have e : hofibMap w₁ w₂ ≫ (isPullback_hofib f' g').isoPullback.hom =
      (isPullback_hofib f g).isoPullback.hom ≫ pullback.map _ _ _ _ _ _ _ wE wP := by
    apply pullback.hom_ext <;> simp only [pullback.map, Category.assoc,
        IsPullback.isoPullback_hom_fst,
      IsPullback.isoPullback_hom_snd, IsPullback.isoPullback_hom_fst_assoc,
      IsPullback.isoPullback_hom_snd_assoc, pullback.lift_fst, pullback.lift_snd]
    · refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun s ↦
        HomotopyFiberProductSimplex.ext ?_ ?_ ?_
      · exact (ConcreteCategory.congr_hom (NatTrans.congr_app w₁ l) s.fst).symm
      · exact (ConcreteCategory.congr_hom (NatTrans.congr_app w₂ l) s.snd).symm
      · refine (whiskerRight_hofibEval f' g' _).trans ((hofibMap_path w₁ w₂ s).trans
          (Eq.trans ?_ (hofibMap_path w w _).symm))
        exact congrArg (· ≫ c) (whiskerRight_hofibEval f g s).symm
    · exact SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso
    (isPullback_hofib f' g').isoPullback.hom)).1 ?_
  rw [e]
  exact (IsWeakEquivalence.of_isIso _).comp h

/-- A square of Kan complexes weakly equivalent to a homotopy pullback square is one. -/
theorem isHomotopyPullback_iff_of_isWeakEquivalence {p : W ⟶ X} {q : W ⟶ Y} {p' : W' ⟶ X'}
    {q' : W' ⟶ Y'} {w : p ≫ f = q ≫ g} {w' : p' ≫ f' = q' ≫ g'} {d : W ⟶ W'} {a : X ⟶ X'}
    {b : Y ⟶ Y'} {c : Z ⟶ Z'} (wp : p ≫ a = d ≫ p') (wq : q ≫ b = d ≫ q')
    (w₁ : f ≫ c = a ≫ f') (w₂ : g ≫ c = b ≫ g') (hd : IsWeakEquivalence d)
    (ha : IsWeakEquivalence a) (hb : IsWeakEquivalence b) (hc : IsWeakEquivalence c) :
    IsHomotopyPullback p q w ↔ IsHomotopyPullback p' q' w' := by
  have e : homotopyFiberProduct.lift p q w ≫ hofibMap w₁ w₂ =
      d ≫ homotopyFiberProduct.lift p' q' w' := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      HomotopyFiberProductSimplex.ext ?_ ?_ ?_
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app wp l) x
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app wq l) x
    · refine (hofibMap_path w₁ w₂ _).trans ((Category.assoc _ _ _).trans
        (congrArg (fst _ _ ≫ ·) ((SSet.yonedaEquiv_symm_comp _ _).trans ?_)))
      refine congrArg SSet.yonedaEquiv.symm ?_
      exact (congrArg (fun φ : W ⟶ Z' ↦ φ.app l x) (by
        rw [Category.assoc, w₁, ← Category.assoc, wp, Category.assoc] :
          (p ≫ f) ≫ c = d ≫ p' ≫ f'))
  constructor
  · intro h
    exact (IsWeakEquivalence.comp_iff_right hd).1
      (e ▸ IsWeakEquivalence.comp h (isWeakEquivalence_hofibMap w₁ w₂ ha hb hc))
  · intro h
    refine (IsWeakEquivalence.comp_iff_left (isWeakEquivalence_hofibMap w₁ w₂ ha hb hc)).1 ?_
    rw [e]
    exact hd.comp h

end

section

variable {X X' X'' Y Y' Y'' Z Z' Z'' : SSet.{u}} [SSet.KanComplex Z] [SSet.KanComplex Z']
  [SSet.KanComplex Z''] {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {f'' : X'' ⟶ Z''}
  {g'' : Y'' ⟶ Z''}

omit [SSet.KanComplex Z''] in
/-- Maps of homotopy fibre products with equal components are equal. -/
theorem hofibMap_congr {a a' : X ⟶ X'} {b b' : Y ⟶ Y'} {c c' : Z ⟶ Z'} {w₁ : f ≫ c = a ≫ f'}
    {w₂ : g ≫ c = b ≫ g'} {w₁' : f ≫ c' = a' ≫ f'} {w₂' : g ≫ c' = b' ≫ g'} (ha : a = a')
    (hb : b = b') (hc : c = c') : hofibMap w₁ w₂ = hofibMap w₁' w₂' := by
  subst ha hb hc
  rfl

/-- Maps of homotopy fibre products compose componentwise. -/
theorem hofibMap_comp {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'} {a' : X' ⟶ X''} {b' : Y' ⟶ Y''}
    {c' : Z' ⟶ Z''} (w₁ : f ≫ c = a ≫ f') (w₂ : g ≫ c = b ≫ g') (w₁' : f' ≫ c' = a' ≫ f'')
    (w₂' : g' ≫ c' = b' ≫ g'') :
    hofibMap w₁ w₂ ≫ hofibMap w₁' w₂' =
      hofibMap (a := a ≫ a') (b := b ≫ b') (c := c ≫ c')
        (by rw [reassoc_of% w₁, w₁', Category.assoc])
        (by rw [reassoc_of% w₂, w₂', Category.assoc]) := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    HomotopyFiberProductSimplex.ext rfl rfl ?_
  refine (hofibMap_path w₁' w₂' _).trans
    (((congrArg (· ≫ c') (hofibMap_path w₁ w₂ x)).trans (Category.assoc _ _ _)).trans ?_)
  exact (hofibMap_path (a := a ≫ a') (b := b ≫ b') (c := c ≫ c')
    (by rw [reassoc_of% w₁, w₁', Category.assoc]) (by rw [reassoc_of% w₂, w₂', Category.assoc])
      x).symm

end

section

variable {W X Y Z X' Y' Z' : SSet.{u}} [SSet.KanComplex Z]

/-- Maps into homotopy fibre products with equal components are equal. -/
theorem homotopyFiberProduct.lift_congr {f : X ⟶ Z} {g : Y ⟶ Z} {p p' : W ⟶ X} {q q' : W ⟶ Y}
    {w : p ≫ f = q ≫ g}
    {w' : p' ≫ f = q' ≫ g} (hp : p = p') (hq : q = q') :
    homotopyFiberProduct.lift p q w = homotopyFiberProduct.lift p' q' w' := by
  subst hp hq
  rfl

/-- A composite with a map into a homotopy fibre product is one. -/
theorem homotopyFiberProduct.comp_lift {V : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {p : W ⟶ X} {q : W ⟶ Y}
    (k : V ⟶ W) (w : p ≫ f = q ≫ g) :
    k ≫ homotopyFiberProduct.lift p q w =
      homotopyFiberProduct.lift (k ≫ p) (k ≫ q) (by rw [Category.assoc, w, Category.assoc]) :=
  rfl

/-- A map into a homotopy fibre product followed by a map of these is one. -/
theorem homotopyFiberProduct.lift_hofibMap [SSet.KanComplex Z'] {f : X ⟶ Z} {g : Y ⟶ Z}
    {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    {p : W ⟶ X} {q : W ⟶ Y} (w : p ≫ f = q ≫ g) {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'}
    (w₁ : f ≫ c = a ≫ f') (w₂ : g ≫ c = b ≫ g') :
    homotopyFiberProduct.lift p q w ≫ hofibMap w₁ w₂ =
      homotopyFiberProduct.lift (p ≫ a) (q ≫ b)
        (by rw [Category.assoc, ← w₁, reassoc_of% w, w₂, Category.assoc]) := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    HomotopyFiberProductSimplex.ext ?_ ?_ ?_
  · rfl
  · rfl
  · refine (hofibMap_path w₁ w₂ _).trans ((Category.assoc _ _ _).trans
      (congrArg (fst _ _ ≫ ·) ((SSet.yonedaEquiv_symm_comp _ _).trans
        (congrArg SSet.yonedaEquiv.symm ?_))))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app w₁ l) (p.app l x)

end

end Canon
