/-
Restriction along a localization of the maps over the nerve of a category.
-/
import Canon.Bridge.Proofs.InfinityCat.LocalizationOver
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.HomologyTheories.Proofs.Currying.Basic
import Canon.HomologyTheories.Proofs.Currying.Invertible
import Canon.Lemmas.InfinityCat.CoCartesianFactor
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.PointwiseInvertible

/-!
# Localizations and maps over the nerve of a category

Let `q : V ⟶ N(C)` be a coCartesian fibration and `f : X ⟶ L` a localization at a class of edges.
Restriction along `f` is an equivalence between full simplicial subsets of the maps over `N(C)`
out of `L` and out of `X`, when the maps in the second invert the class and the two sets of
vertices correspond.  The parameters of families of maps are carried through the complexes of
maps into `V`: transformations into `Fun(K, N(C))` with the class of an identity are constant,
and `Fun(K, q)` lifts invertible transformations.

## Main results

* `InfinityCat.hasRigidTransformations_ihom_nerve`, `InfinityCat.liftsInvertibleTransformations`
* `InfinityCat.exists_isEquivalence_restriction_over`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open HomologyTheories (cylinderHom cylinderHom_fst cylinderHom_comp_iff)

noncomputable section

namespace InfinityCat

variable {X L K V S A : SSet.{u}} {C : Type u} [Category.{0} C]

/-- An invertible transformation composed with a map is invertible. -/
theorem IsInvertibleTransformation.postcomp {h : A ⊗ Δ[1] ⟶ V} (hh : IsInvertibleTransformation h)
    (ψ : V ⟶ S) : IsInvertibleTransformation (h ≫ ψ) := fun k =>
  isInvertibleEdge_of_edge_eq (by rw [← Category.assoc, yonedaEquiv_comp]; rfl) ((hh k).map ψ)

/-- An invertible transformation restricted along a map is invertible. -/
theorem IsInvertibleTransformation.precomp {h : A ⊗ Δ[1] ⟶ V} (hh : IsInvertibleTransformation h)
    (w : X ⟶ A) : IsInvertibleTransformation (w ▷ Δ[1] ≫ h) := fun k => by
  refine isInvertibleEdge_of_edge_eq ?_ (hh (w.app _ k))
  rw [lift_whiskerRight_assoc, SSet.const_comp]

/-- An invertible transformation into a complex of maps has invertible values. -/
theorem IsInvertibleTransformation.uncurry_values {T : A ⊗ Δ[1] ⟶ (ihom K).obj V}
    (hT : IsInvertibleTransformation T) :
    IsInvertibleTransformation ((α_ K A Δ[1]).hom ≫ MonoidalClosed.uncurry T) := by
  rintro ⟨k, a⟩
  refine isInvertibleEdge_of_edge_eq ?_ ((hT a).map (Canon.evalVertex k V))
  change (Canon.evalVertex k V).app _ (SSet.yonedaEquiv _) = _
  rw [← yonedaEquiv_comp, Canon.comp_evalVertex, uncurry_natural_left]
  refine congrArg SSet.yonedaEquiv ?_
  ext m t
  rfl

/-- An edge that is coCartesian over an invertible edge of the nerve of a category is
invertible. -/
theorem IsCoCartesianEdge.isInvertibleEdge_of_isInvertibleEdge {p : V ⟶ nerve C}
    [Quasicategory V] {a b : V _⦋0⦌} {e : Edge a b} (he : IsCoCartesianEdge p e.edge)
    (hp : IsInvertibleEdge (e.map p)) : IsInvertibleEdge e := by
  obtain ⟨g, l, ⟨σ⟩, ⟨τ⟩⟩ := hp
  have h₁ : arrowBelow p e ≫ nerve.homEquiv g = 𝟙 _ :=
    (nerve.homEquiv_comp σ).trans (nerve.homEquiv_id _)
  have h₂ : nerve.homEquiv g ≫ arrowBelow p e = 𝟙 _ := by
    have hl : nerve.homEquiv l ≫ arrowBelow p e = 𝟙 _ :=
      (nerve.homEquiv_comp τ).trans (nerve.homEquiv_id _)
    have : nerve.homEquiv l = nerve.homEquiv g := by
      rw [← Category.comp_id (nerve.homEquiv l), ← h₁, reassoc_of% hl]
    rwa [this] at hl
  obtain ⟨r, hr, ⟨c⟩⟩ := he.exists_comp_eq (Edge.id a) (nerve.homEquiv g)
    (h₁.trans (arrowBelow_id a).symm)
  have er := (Truncated.HomotopyCategory.homMk_comp_homMk c.toTruncated).trans
    (Truncated.HomotopyCategory.homMk_id _)
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq (Truncated.HomotopyCategory.homMk r.toTruncated ≫
    Truncated.HomotopyCategory.homMk e.toTruncated)
  obtain ⟨sd⟩ := (TwoCells.nonempty_compStruct_iff r e d).2 hd.symm
  have re := he.eq_of_comp_eq (r := d) (r' := Edge.id b)
    (by rw [← arrowBelow_comp sd, hr, h₂, arrowBelow_id])
    (by rw [hd, reassoc_of% er]
        exact ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
          (Category.comp_id _)).symm)
  rw [hd] at re
  exact (isInvertibleEdge_iff_edge e).2 ((SSet.isInvertibleEdge_iff_isIso_homMk e).2
    ⟨_, er, re.trans (Truncated.HomotopyCategory.homMk_id _)⟩)

/-- Composition with a coCartesian fibration over the nerve of a category lifts invertible
transformations of families. -/
theorem liftsInvertibleTransformations {q : V ⟶ nerve C} (hq : IsCoCartesianFibration q)
    [Quasicategory V] (K : SSet.{u}) : LiftsInvertibleTransformations ((ihom K).map q) := by
  intro B φ β hβ₀ hβ
  have hι : (ι₀ : K ⊗ B ⟶ (K ⊗ B) ⊗ Δ[1]) ≫ (α_ K B Δ[1]).hom = K ◁ ι₀ := by
    ext m z <;> rfl
  obtain ⟨G, hG, G₀, hGc⟩ := hq.exists_coCartesian_homotopy (uncurry φ)
    ((α_ K B Δ[1]).hom ≫ uncurry β) (by
      rw [← Category.assoc, hι, ← uncurry_natural_left, hβ₀, uncurry_natural_right])
  refine ⟨curry ((α_ K B Δ[1]).inv ≫ G), ?_, ?_, ?_⟩
  · rw [← curry_natural_right, Category.assoc, hG, Iso.inv_hom_id_assoc, curry_uncurry]
  · rw [← curry_natural_left, ← hι, Category.assoc, Iso.hom_inv_id_assoc, G₀, curry_uncurry]
  · refine HomologyTheories.isInvertibleTransformation_ihom _ ?_
    rw [uncurry_curry, Iso.hom_inv_id_assoc]
    intro z
    refine (hGc z).isInvertibleEdge_of_isInvertibleEdge ?_
    refine isInvertibleEdge_of_edge_eq ?_ (hβ.uncurry_values z)
    show SSet.yonedaEquiv _ = q.app _ (SSet.yonedaEquiv _)
    rw [← yonedaEquiv_comp, Category.assoc, hG]

/-- Transformations into a complex of maps to the nerve of a category with the class of an
identity are constant. -/
theorem hasRigidTransformations_ihom_nerve (K : SSet.{u}) :
    HasRigidTransformations ((ihom K).obj (nerve C)) := by
  intro B g a h₀ h₁ h
  obtain ⟨σ, s₂, s₀, s₁⟩ := (cylinderHom_comp_iff h₀ h₁ (ι₀_fst_assoc _ g) (ι₁_fst_assoc _ g)
    (ι₀_fst_assoc _ g) (ι₁_fst_assoc _ g)).1 (by rw [h, Category.id_comp])
  have side : ∀ (i : Fin 3) (b : B ⊗ Δ[1] ⟶ (ihom K).obj (nerve C)),
      B ◁ SSet.stdSimplex.map (SimplexCategory.δ i) ≫ σ = b →
        (K ⊗ B) ◁ SSet.stdSimplex.map (SimplexCategory.δ i) ≫ (α_ K B Δ[2]).hom ≫ uncurry σ =
          (α_ K B Δ[1]).hom ≫ uncurry b := by
    rintro i _ rfl
    rw [uncurry_natural_left]
    exact associator_naturality_right_assoc _ _ _ _
  have hfst : (α_ K B Δ[1]).hom ≫ uncurry (fst B Δ[1] ≫ g) = fst _ _ ≫ uncurry g := by
    rw [uncurry_natural_left, ← Category.assoc]
    refine congrArg (· ≫ uncurry g) ?_
    ext m z <;> rfl
  have key := nerve_third_side (i := 2) (c := 1) (by decide) (by decide) (by decide) (by decide)
    ((α_ K B Δ[2]).hom ≫ uncurry σ) (uncurry g) ((side 0 _ s₀).trans hfst)
    ((side 1 _ s₁).trans hfst)
  rw [side 2 _ s₂, ← hfst, cancel_epi] at key
  exact uncurry_injective key

/-- The map of a vertex obtained by exchanging variables is an evaluation. -/
theorem homVertexEquiv_symm_swapVariables_app (φ : L ⟶ (ihom K).obj V) (k : K _⦋0⦌) :
    (homVertexEquiv L V).symm ((swapVariables φ).app _ k) = φ ≫ Canon.evalVertex k V := by
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, swapVariables, uncurry_curry,
    Canon.comp_evalVertex, ← Category.assoc]
  refine congrArg (· ≫ uncurry φ) ?_
  ext m z <;> rfl

/-- Evaluation commutes with composition with a map. -/
theorem evalVertex_comp_naturality (g : A ⟶ (ihom K).obj V) (q : V ⟶ S) (k : K _⦋0⦌) :
    (g ≫ (ihom K).map q) ≫ Canon.evalVertex k S = (g ≫ Canon.evalVertex k V) ≫ q := by
  rw [Canon.comp_evalVertex, Canon.comp_evalVertex, uncurry_natural_right, Category.assoc]

/-- Exchange of variables commutes with composition with a map. -/
theorem swapVariables_comp_map (g : K ⟶ (ihom X).obj V) (q : V ⟶ S) :
    swapVariables (g ≫ (ihom X).map q) = swapVariables g ≫ (ihom K).map q := by
  rw [swapVariables, swapVariables, ← curry_natural_right, uncurry_natural_right, Category.assoc]

/-- Exchange of variables turns substitution in the parameter into restriction. -/
theorem swapVariables_comp_left (w : A ⟶ K) (g : K ⟶ (ihom X).obj V) :
    swapVariables (w ≫ g) = swapVariables g ≫ (pre w).app V := by
  rw [← swapVariables_swapVariables (swapVariables g ≫ (pre w).app V), swapVariables_comp_pre,
    swapVariables_swapVariables]

/-- The maps out of a parameter that are constant. -/
def constantFamily (K S : SSet.{u}) : S ⟶ (ihom K).obj S :=
  curry (snd K S)

/-- A constant family is carried by exchange of variables to the constant family on a map. -/
theorem swapVariables_const (g : X ⟶ S) :
    swapVariables (SSet.const (X := K) (homVertexEquiv X S g)) = g ≫ constantFamily K S := by
  rw [← HomologyTheories.curry_fst_comp, swapVariables, uncurry_curry, constantFamily,
    ← curry_natural_left]
  refine congrArg curry ?_
  ext m z
  rfl

/-- Restriction in the parameter keeps constant families. -/
theorem constantFamily_comp_pre (w : A ⟶ K) :
    constantFamily K S ≫ (pre w).app S = constantFamily A S := by
  refine uncurry_injective ?_
  rw [uncurry_pre_app, constantFamily, constantFamily, uncurry_curry, uncurry_curry,
    whiskerRight_snd]

/-- Exchange of the parameter and the point of a cylinder. -/
def exchangeCylinder (X K : SSet.{u}) : X ⊗ (K ⊗ Δ[1]) ⟶ K ⊗ (X ⊗ Δ[1]) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

/-- A transformation between families, with the parameter as the variable. -/
def swapTransformation (a : X ⊗ Δ[1] ⟶ (ihom K).obj V) : K ⊗ Δ[1] ⟶ (ihom X).obj V :=
  curry (exchangeCylinder X K ≫ uncurry a)

/-- The start of an exchanged transformation. -/
theorem ι₀_swapTransformation (a : X ⊗ Δ[1] ⟶ (ihom K).obj V) :
    ι₀ ≫ swapTransformation a = swapVariables (ι₀ ≫ a) := by
  rw [swapTransformation, swapVariables, ← curry_natural_left, uncurry_natural_left,
    ← Category.assoc, ← Category.assoc]
  refine congrArg (fun z => curry (z ≫ uncurry a)) ?_
  ext m z <;> rfl

/-- The end of an exchanged transformation. -/
theorem ι₁_swapTransformation (a : X ⊗ Δ[1] ⟶ (ihom K).obj V) :
    ι₁ ≫ swapTransformation a = swapVariables (ι₁ ≫ a) := by
  rw [swapTransformation, swapVariables, ← curry_natural_left, uncurry_natural_left,
    ← Category.assoc, ← Category.assoc]
  refine congrArg (fun z => curry (z ≫ uncurry a)) ?_
  ext m z <;> rfl

/-- An exchanged transformation over a constant family lies over the map. -/
theorem swapTransformation_comp_map (a : X ⊗ Δ[1] ⟶ (ihom K).obj V) {q : V ⟶ S} {g : X ⟶ S}
    (h : a ≫ (ihom K).map q = fst X Δ[1] ≫ g ≫ constantFamily K S) :
    swapTransformation a ≫ (ihom X).map q = SSet.const (homVertexEquiv X S g) := by
  rw [swapTransformation, ← curry_natural_right, Category.assoc, ← uncurry_natural_right, h,
    uncurry_natural_left, uncurry_natural_left, constantFamily, uncurry_curry, whiskerLeft_snd,
    whiskerLeft_snd_assoc, ← HomologyTheories.curry_fst_comp]
  refine congrArg curry ?_
  ext m z
  rfl

/-- An exchanged invertible transformation is invertible. -/
theorem IsInvertibleTransformation.swap [Quasicategory V] {a : X ⊗ Δ[1] ⟶ (ihom K).obj V}
    (ha : IsInvertibleTransformation a) : IsInvertibleTransformation (swapTransformation a) := by
  refine HomologyTheories.isInvertibleTransformation_ihom _ ?_
  rw [swapTransformation, uncurry_curry]
  refine Eq.subst (motive := fun z => IsInvertibleTransformation z) ?_
    (ha.uncurry_values.precomp (β_ X K).hom)
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ uncurry a) ?_
  ext m z <;> rfl

/-- An invertible transformation over a map between families in a full simplicial subset of the
maps over it is a natural equivalence in that subset. -/
theorem areNaturallyEquivalent_of_over [Quasicategory V] {q : V ⟶ S} [InnerFibration q]
    {g : X ⟶ S} {Q : Set (((ihom X).obj V) _⦋0⦌)}
    {u v : K ⟶ ((fibre ((ihom X).map q) (homVertexEquiv X S g) ⊓
      fullSubcomplex ((ihom X).obj V) Q : ((ihom X).obj V).Subcomplex) : SSet.{u})}
    (H : K ⊗ Δ[1] ⟶ (ihom X).obj V) (h₀ : ι₀ ≫ H = u ≫ Subcomplex.ι _)
    (h₁ : ι₁ ≫ H = v ≫ Subcomplex.ι _)
    (hH : H ≫ (ihom X).map q = SSet.const (homVertexEquiv X S g))
    (hi : IsInvertibleTransformation H) : AreNaturallyEquivalent u v := by
  have hle : Subcomplex.range H ≤
      fibre ((ihom X).map q) (homVertexEquiv X S g) ⊓ fullSubcomplex ((ihom X).obj V) Q := by
    refine le_inf (range_le_fibre _ _ _ hH) (range_le_fullSubcomplex _ fun z => ?_)
    obtain ⟨k, t⟩ := z
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases j
    · exact congrArg (fun φ : K ⟶ (ihom X).obj V => φ.app _ k) h₀ ▸
        (vertex_mem_fullSubcomplex_iff _).1 (u.app _ k).2.2
    · exact congrArg (fun φ : K ⟶ (ihom X).obj V => φ.app _ k) h₁ ▸
        (vertex_mem_fullSubcomplex_iff _).1 (v.app _ k).2.2
  refine ⟨Subcomplex.lift H hle, ?_, ?_, fun k => ?_⟩
  · rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, h₀]
  · rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, h₁]
  · let e := SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ Subcomplex.lift H hle)
    obtain ⟨r, hr⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 e.2.1
    obtain rfl : r = SimplexCategory.σ 0 := Subsingleton.elim _ _
    have he : IsInvertibleEdge (Edge.mk' e.1) := hi k
    obtain ⟨e', he', hinv⟩ := exists_invertible_fibre_edge (q := (ihom X).map q) he
      (s := homVertexEquiv X S g) hr.symm
    obtain rfl : (Subcomplex.homOfLE (inf_le_left :
        fibre ((ihom X).map q) (homVertexEquiv X S g) ⊓ fullSubcomplex ((ihom X).obj V) Q ≤
          fibre _ _)).app _ e = e' := Subtype.ext he'.symm
    exact HomologyTheories.isInvertibleEdge_inf_fullSubcomplex _ _ e hinv

/-- **Restriction along a localization of maps over the nerve of a category.**  For a coCartesian
fibration `q : V ⟶ N(C)`, restriction along a localization `f : X ⟶ L` is an equivalence from
the maps over `N(C)` in a set `P` to those in a set `Q`, when the maps in `Q` invert the class,
`f` carries `P` to `Q`, and a map is in `P` as soon as its restriction is equivalent over the base
to a map in `Q`. -/
theorem exists_isEquivalence_restriction_over {q : V ⟶ nerve C} (hq : IsCoCartesianFibration q)
    [Quasicategory V] {W : X _⦋1⦌ → Prop} {f : X ⟶ L} (hf : IsLocalizationAt W f)
    (p : L ⟶ nerve C) (P : Set (((ihom L).obj V) _⦋0⦌)) (Q : Set (((ihom X).obj V) _⦋0⦌))
    (hQW : ∀ h : X ⟶ V, h ≫ q = f ≫ p → homVertexEquiv X V h ∈ Q →
      LocalizationExistence.InvertsEdges W h)
    (hPQ : ∀ φ : L ⟶ V, φ ≫ q = p → homVertexEquiv L V φ ∈ P →
      homVertexEquiv X V (f ≫ φ) ∈ Q)
    (hQP : ∀ (φ : L ⟶ V) (h : X ⟶ V), φ ≫ q = p → homVertexEquiv X V h ∈ Q →
      AreNaturallyEquivalentOver q (f ≫ φ) h → homVertexEquiv L V φ ∈ P) :
    ∃ R : ((fibre ((ihom L).map q) (homVertexEquiv L _ p) ⊓
          fullSubcomplex ((ihom L).obj V) P : ((ihom L).obj V).Subcomplex) : SSet.{u}) ⟶
        ((fibre ((ihom X).map q) (homVertexEquiv X _ (f ≫ p)) ⊓
          fullSubcomplex ((ihom X).obj V) Q : ((ihom X).obj V).Subcomplex) : SSet.{u}),
      R ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (pre f).app V ∧ IsEquivalence R := by
  have := hq.1
  set M := fibre ((ihom L).map q) (homVertexEquiv L _ p) ⊓ fullSubcomplex ((ihom L).obj V) P
  set T := fibre ((ihom X).map q) (homVertexEquiv X _ (f ≫ p)) ⊓
    fullSubcomplex ((ihom X).obj V) Q
  have hMι : M.ι ≫ (ihom L).map q = SSet.const (homVertexEquiv L _ p) := by
    change (Subcomplex.homOfLE inf_le_left ≫ (fibre _ _).ι) ≫ _ = _
    rw [Category.assoc, fibre_ι_comp, SSet.comp_const]
  have hTι : T.ι ≫ (ihom X).map q = SSet.const (homVertexEquiv X _ (f ≫ p)) := by
    change (Subcomplex.homOfLE inf_le_left ≫ (fibre _ _).ι) ≫ _ = _
    rw [Category.assoc, fibre_ι_comp, SSet.comp_const]
  have over : ∀ {Y : SSet.{u}} {g : Y ⟶ nerve C} (k : (ihom Y).obj V _⦋0⦌),
      ((ihom Y).map q).app _ k = homVertexEquiv Y _ g →
        (homVertexEquiv Y V).symm k ≫ q = g := fun {Y g} k hk =>
    (homVertexEquiv Y _).injective (by
      refine Eq.trans ?_ hk
      rw [← (homVertexEquiv Y V).apply_symm_apply k, Equiv.symm_apply_apply]
      rfl)
  have hle : Subcomplex.range (M.ι ≫ (pre f).app V) ≤ T := by
    refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun x => ?_)
    · rw [Category.assoc, ← (pre f).naturality, reassoc_of% hMι, SSet.const_comp]
      rfl
    · have hx := hPQ _ (over _ ((vertex_mem_fibre_iff _ _ _).1 x.2.1))
        (((homVertexEquiv L V).apply_symm_apply x.1).symm ▸
          (vertex_mem_fullSubcomplex_iff _).1 x.2.2)
      change ((pre f).app V).app _ x.1 ∈ Q
      rw [← (homVertexEquiv L V).apply_symm_apply x.1]
      exact hx
  let R : (M : SSet.{u}) ⟶ T := Subcomplex.lift _ hle
  have hR : R ≫ T.ι = M.ι ≫ (pre f).app V := Subcomplex.lift_ι _ _
  have hvT : ∀ k : (T : SSet.{u}) _⦋0⦌,
      homVertexEquiv X V (swapVariables T.ι ≫ Canon.evalVertex k V) = k.1 := fun k => by
    rw [← homVertexEquiv_symm_swapVariables_app, swapVariables_swapVariables,
      Equiv.apply_symm_apply]
    rfl
  have hTQ : ∀ k : (T : SSet.{u}) _⦋0⦌,
      homVertexEquiv X V (swapVariables T.ι ≫ Canon.evalVertex k V) ∈ Q := fun k => by
    rw [hvT]
    exact (vertex_mem_fullSubcomplex_iff _).1 k.2.2
  have hswapT : swapVariables T.ι ≫ (ihom (T : SSet.{u})).map q =
      f ≫ p ≫ constantFamily (T : SSet.{u}) _ := by
    rw [← swapVariables_comp_map, hTι, swapVariables_const, Category.assoc]
  have hinv : LocalizationExistence.InvertsEdges W (swapVariables T.ι) := fun e he => by
    refine (isInvertibleEdge_iff_edge (Edge.mk' _)).1 ?_
    rw [isInvertibleEdge_iff_isEquivalenceEdge, isEquivalenceEdge_iff_evalVertex]
    intro k
    rw [← isInvertibleEdge_iff_isEquivalenceEdge]
    refine CobordismGeneral.Localisation.isInvertibleEdge_mk'
      (hQW (swapVariables T.ι ≫ Canon.evalVertex k V) ?_ (hTQ k) e he)
    rw [← evalVertex_comp_naturality, hswapT, Category.assoc, Category.assoc,
      show constantFamily (T : SSet.{u}) (nerve C) ≫ Canon.evalVertex k _ = 𝟙 _ by
        rw [Canon.comp_evalVertex, constantFamily, uncurry_curry, lift_snd],
      Category.comp_id]
  obtain ⟨φ, a, hφ, a₀, a₁, haq, ha⟩ := exists_extension_over hf ((ihom (T : SSet.{u})).map q)
    (hasRigidTransformations_ihom_nerve _) (liftsInvertibleTransformations hq _)
    (p ≫ constantFamily (T : SSet.{u}) _) (swapVariables T.ι) hswapT hinv
  have hG : Subcomplex.range (swapVariables φ) ≤ M := by
    refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun k => ?_)
    · rw [← swapVariables_swapVariables (swapVariables φ ≫ (ihom L).map q),
        swapVariables_comp_map, swapVariables_swapVariables, hφ, ← swapVariables_const,
        swapVariables_swapVariables]
    have hev : constantFamily (T : SSet.{u}) (nerve C) ≫ Canon.evalVertex k _ = 𝟙 _ := by
      rw [Canon.comp_evalVertex, constantFamily, uncurry_curry, lift_snd]
    have hψ : (φ ≫ Canon.evalVertex k V) ≫ q = p := by
      rw [← evalVertex_comp_naturality, hφ, Category.assoc, hev, Category.comp_id]
    rw [← (homVertexEquiv L V).apply_symm_apply ((swapVariables φ).app _ k),
      homVertexEquiv_symm_swapVariables_app]
    refine hQP _ _ hψ (hTQ k) (areNaturallyEquivalentOver_of_transformation
      (a ≫ Canon.evalVertex k V) (by rw [← Category.assoc, a₀, Category.assoc])
      (by rw [← Category.assoc, a₁]) ?_ (ha.postcomp _))
    rw [← evalVertex_comp_naturality, haq, Category.assoc, Category.assoc, Category.assoc, hev,
      Category.comp_id, Category.assoc, hψ]
  let G : (T : SSet.{u}) ⟶ M := Subcomplex.lift _ hG
  have hG' : G ≫ M.ι = swapVariables φ := Subcomplex.lift_ι _ _
  have hGR : AreNaturallyEquivalent (G ≫ R) (𝟙 _) :=
    areNaturallyEquivalent_of_over (swapTransformation a)
      (by rw [ι₀_swapTransformation, a₀, Category.assoc, hR, reassoc_of% hG',
        ← swapVariables_swapVariables (swapVariables φ ≫ (pre f).app V), swapVariables_comp_pre,
        swapVariables_swapVariables])
      (by rw [ι₁_swapTransformation, a₁, swapVariables_swapVariables, Category.id_comp])
      (swapTransformation_comp_map a (by rw [haq, Category.assoc]))
      ha.swap
  have hcst : (p ≫ constantFamily (T : SSet.{u}) (nerve C)) ≫ (pre R).app _ =
      p ≫ constantFamily (M : SSet.{u}) _ := by
    rw [Category.assoc, constantFamily_comp_pre]
  obtain ⟨γ, γ₀, γ₁, hγq, hγ⟩ := exists_transformation_over hf ((ihom (M : SSet.{u})).map q)
    (hasRigidTransformations_ihom_nerve _) (p := p ≫ constantFamily (M : SSet.{u}) _)
    (φ := φ ≫ (pre R).app V) (φ' := swapVariables M.ι)
    (by rw [Category.assoc, ← (pre R).naturality, reassoc_of% hφ, constantFamily_comp_pre])
    (by rw [← swapVariables_comp_map, hMι, swapVariables_const])
    (a ≫ (pre R).app V) (by rw [← Category.assoc, a₀, Category.assoc])
    (by rw [← Category.assoc, a₁, ← swapVariables_comp_left, hR, swapVariables_comp_pre])
    (by rw [Category.assoc, ← (pre R).naturality, reassoc_of% haq, constantFamily_comp_pre])
    (ha.postcomp _)
  have hRG : AreNaturallyEquivalent (R ≫ G) (𝟙 _) :=
    areNaturallyEquivalent_of_over (swapTransformation γ)
      (by
        have e := congrArg swapVariables (swapVariables_comp_left R (swapVariables φ))
        rw [swapVariables_swapVariables, swapVariables_swapVariables] at e
        rw [ι₀_swapTransformation, γ₀, Category.assoc, hG', e])
      (by rw [ι₁_swapTransformation, γ₁, swapVariables_swapVariables, Category.id_comp])
      (swapTransformation_comp_map γ hγq) hγ.swap
  have : Quasicategory (M : SSet.{u}) := quasicategory_inf_fullSubcomplex _ _
  have : Quasicategory (T : SSet.{u}) := quasicategory_inf_fullSubcomplex _ _
  exact ⟨R, hR, inferInstance, inferInstance, G, hRG.symm, hGR⟩

end InfinityCat

end
