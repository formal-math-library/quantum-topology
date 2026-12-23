import Canon.Bridge.Proofs.InfinityCat.CatLimits.ConeSpaceFibration
import Canon.Bridge.Proofs.InfinityCat.Equivalence.FibrewiseTrivial
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeExtensionBackward
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RightFibrationContractible

/-!
# The spaces of cones with a given apex, as functions of the shape

The cones with apex `x` over a diagram `p : K ⟶ X` in a quasicategory form a Kan complex.
Restriction along an inclusion of shapes is a Kan fibration between them, a trivial fibration when
the shape retracts backwards into the smaller one, and turns pushouts of shapes into pullbacks.

## Main definitions and results

* `SSet.coneFibre p x`: the cones with apex `x`; `SSet.coneFibreMap`: restriction.
* `SSet.fibration_coneFibreMap`, `SSet.rlp_coneFibreMap_of_deformation_range`.
* `SSet.isPullback_coneFibreMap`.

See more: Lurie, *Higher topos theory*, Propositions 2.1.2.5 and 4.2.1.6.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits Opposite
  HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace SSet

variable {K K' X : SSet.{u}} {p : K ⟶ X} {p' : K' ⟶ X}

/-- Restriction of cones along a map of shapes to a diagram equal to the restricted one. -/
noncomputable def coneRestrict (f : K' ⟶ K) (h : f ≫ p = p') : coneSpace p ⟶ coneSpace p' :=
  ShapeIso.coneSpaceMap f p ≫ eqToHom (by rw [h])

/-- Restriction keeps the apex. -/
theorem coneRestrict_snd (f : K' ⟶ K) (h : f ≫ p = p') :
    coneRestrict f h ≫ pullback.snd _ _ = pullback.snd _ _ := by
  subst h
  rw [coneRestrict, eqToHom_refl, Category.comp_id, coneSpaceMap_comp_snd]

/-- The legs of a restricted family of cones. -/
theorem coneSpaceCylinder_comp_coneRestrict {Z : SSet.{u}} (f : K' ⟶ K) (h : f ≫ p = p')
    (φ : Z ⟶ coneSpace p) :
    coneSpaceCylinder (φ ≫ coneRestrict f h) = ((Z ◁ f) ▷ Δ[1]) ≫ coneSpaceCylinder φ := by
  subst h
  rw [coneRestrict, eqToHom_refl, Category.comp_id, coneSpaceCylinder_comp_coneSpaceMap]

/-- The cones over `p` with apex `x`. -/
noncomputable abbrev coneFibre (p : K ⟶ X) (x : X _⦋0⦌) : (coneSpace p).Subcomplex :=
  vertexFibre (pullback.snd _ _ : coneSpace p ⟶ X) (yonedaEquiv.symm x)

/-- A family of cones has apex `x` when its apex map is constant at `x`. -/
theorem range_le_coneFibre {Z : SSet.{u}} {x : X _⦋0⦌} (φ : Z ⟶ coneSpace p)
    (h : φ ≫ pullback.snd _ _ = stdSimplex.isTerminalObj₀.from Z ≫ yonedaEquiv.symm x) :
    Subcomplex.range φ ≤ coneFibre p x := by
  rintro m - ⟨z, rfl⟩
  exact ⟨(stdSimplex.isTerminalObj₀.from Z).app m z,
    (ConcreteCategory.congr_hom (NatTrans.congr_app h m) z).symm⟩

/-- The apex map of a family of cones with apex `x`. -/
theorem coneFibre_ι_snd (p : K ⟶ X) (x : X _⦋0⦌) :
    (coneFibre p x).ι ≫ pullback.snd _ _ =
      stdSimplex.isTerminalObj₀.from _ ≫ yonedaEquiv.symm x := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  obtain ⟨t, ht⟩ := z.2
  exact ht.symm.trans (congrArg ((yonedaEquiv.symm x).app m) (eq_of_stdSimplex_zero _ _))

/-- The apex map of a family in the cones with apex `x`. -/
theorem comp_coneFibre_ι_snd {Z : SSet.{u}} {x : X _⦋0⦌} (φ : Z ⟶ coneFibre p x) :
    (φ ≫ (coneFibre p x).ι) ≫ pullback.snd _ _ =
      stdSimplex.isTerminalObj₀.from Z ≫ yonedaEquiv.symm x :=
  (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (coneFibre_ι_snd p x)).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ yonedaEquiv.symm x) (stdSimplex.isTerminalObj₀.hom_ext _ _))))

variable (x : X _⦋0⦌)

/-- Restriction between the cones with apex `x`. -/
noncomputable def coneFibreMap (f : K' ⟶ K) (h : f ≫ p = p') :
    (coneFibre p x : SSet.{u}) ⟶ coneFibre p' x :=
  Subcomplex.lift ((coneFibre p x).ι ≫ coneRestrict f h) (range_le_coneFibre _ (by
    rw [Category.assoc, coneRestrict_snd, coneFibre_ι_snd]))

/-- Restriction between the cones with apex `x`, in the space of all cones. -/
theorem coneFibreMap_ι (f : K' ⟶ K) (h : f ≫ p = p') :
    coneFibreMap x f h ≫ (coneFibre p' x).ι = (coneFibre p x).ι ≫ coneRestrict f h :=
  Subcomplex.lift_ι _ _

/-- Restriction along the identity. -/
theorem coneFibreMap_id (h : 𝟙 K ≫ p = p) :
    coneFibreMap x (𝟙 K) h = 𝟙 (coneFibre p x : SSet.{u}) := by
  rw [← cancel_mono (coneFibre p x).ι, coneFibreMap_ι, Category.id_comp]
  refine coneSpace_hom_ext_cylinder ?_ ?_
  · rw [coneSpaceCylinder_comp_coneRestrict, MonoidalCategory.whiskerLeft_id, id_whiskerRight,
      Category.id_comp]
  · rw [Category.assoc, coneRestrict_snd]

/-- Restriction along a composite. -/
theorem coneFibreMap_comp {K'' : SSet.{u}} {p'' : K'' ⟶ X} (f : K' ⟶ K) (h : f ≫ p = p')
    (g : K'' ⟶ K') (h' : g ≫ p' = p'') :
    coneFibreMap x f h ≫ coneFibreMap x g h' =
      coneFibreMap x (g ≫ f) ((Category.assoc _ _ _).trans ((congrArg (g ≫ ·) h).trans h')) := by
  rw [← cancel_mono (coneFibre p'' x).ι, Category.assoc, coneFibreMap_ι, ← Category.assoc,
    coneFibreMap_ι, coneFibreMap_ι, Category.assoc]
  refine coneSpace_hom_ext_cylinder ?_ ?_
  · rw [← Category.assoc, coneSpaceCylinder_comp_coneRestrict,
      coneSpaceCylinder_comp_coneRestrict, coneSpaceCylinder_comp_coneRestrict,
      ← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp]
  · simp only [Category.assoc, coneRestrict_snd]

variable [Quasicategory X]

/-- The cones with a given apex form a Kan complex. -/
theorem kanComplex_coneFibre (p : K ⟶ X) : KanComplex (coneFibre p x : SSet.{u}) :=
  kanComplex_vertexFibre (isRightFibration_coneSpace_snd p) _

/-- Restriction along a subcomplex is a Kan fibration on the cones with a given apex. -/
theorem fibration_coneFibreMap_subcomplex (W : K.Subcomplex) {pW : (W : SSet.{u}) ⟶ X}
    (h : W.ι ≫ p = pW) : Fibration (coneFibreMap x W.ι h) := by
  subst h
  have := kanComplex_coneFibre x p
  have := kanComplex_coneFibre x (W.ι ≫ p)
  refine fibration_of_isRightFibration fun n i hi ↦ ⟨fun {f g} sq ↦ ?_⟩
  have := isRightFibration_coneSpaceMap p W n i hi
  have sq' : CommSq (f ≫ (coneFibre p x).ι) Λ[n + 1, i].ι (ShapeIso.coneSpaceMap W.ι p)
      (g ≫ (coneFibre (W.ι ≫ p) x).ι) :=
    ⟨by
      rw [← Category.assoc (Λ[n + 1, i].ι), ← sq.w, Category.assoc, Category.assoc, coneFibreMap_ι,
        coneRestrict, eqToHom_refl, Category.comp_id]⟩
  have hl : sq'.lift ≫ pullback.snd _ _ =
      stdSimplex.isTerminalObj₀.from _ ≫ yonedaEquiv.symm x := by
    rw [← coneSpaceMap_comp_snd W.ι p, reassoc_of% sq'.fac_right]
    simpa using comp_coneFibre_ι_snd g
  refine ⟨⟨⟨Subcomplex.lift sq'.lift (range_le_coneFibre _ hl), ?_, ?_⟩⟩⟩
  · refine (cancel_mono (coneFibre p x).ι).1 ?_
    rw [Category.assoc, Subcomplex.lift_ι, sq'.fac_left]
  · refine (cancel_mono (coneFibre (W.ι ≫ p) x).ι).1 ?_
    rw [Category.assoc, coneFibreMap_ι, coneRestrict, eqToHom_refl, Category.comp_id,
      Subcomplex.lift_ι_assoc, sq'.fac_right]

omit [Quasicategory X] in
/-- Restriction along an inclusion is restriction to its image followed by an isomorphism. -/
theorem exists_isIso_coneFibreMap_range (j : K' ⟶ K) [Mono j] (h : j ≫ p = p') :
    ∃ e : (coneFibre ((Subcomplex.range j).ι ≫ p) x : SSet.{u}) ⟶ coneFibre p' x,
      IsIso e ∧ coneFibreMap x j h = coneFibreMap x (Subcomplex.range j).ι rfl ≫ e := by
  subst h
  let W := Subcomplex.range j
  let e : K' ⟶ (W : SSet.{u}) := Subcomplex.toRange j
  have he : e ≫ W.ι = j := Subcomplex.toRange_ι j
  have he' : e ≫ W.ι ≫ p = j ≫ p := by rw [← Category.assoc, he]
  have hi : inv e ≫ j ≫ p = W.ι ≫ p := by rw [IsIso.inv_comp_eq, he']
  refine ⟨coneFibreMap x e he', ⟨coneFibreMap x (inv e) hi, ?_, ?_⟩, ?_⟩
  · rw [coneFibreMap_comp]
    convert coneFibreMap_id x (Category.id_comp _) using 2
    exact IsIso.inv_hom_id e
  · rw [coneFibreMap_comp]
    convert coneFibreMap_id x (Category.id_comp _) using 2
    exact IsIso.hom_inv_id e
  · rw [coneFibreMap_comp]
    congr 1

/-- Restriction along an inclusion of shapes is a Kan fibration on the cones with a given apex. -/
theorem fibration_coneFibreMap (j : K' ⟶ K) [Mono j] (h : j ≫ p = p') :
    Fibration (coneFibreMap x j h) := by
  have := fibration_coneFibreMap_subcomplex x (Subcomplex.range j) (p := p) rfl
  obtain ⟨e, he, heq⟩ := exists_isIso_coneFibreMap_range x j h
  rw [heq]
  infer_instance

/-- Restriction to a part into which the shape retracts backwards is a trivial fibration on the
cones with a given apex. -/
theorem rlp_coneFibreMap_of_deformation (W : K.Subcomplex) (D : K ⊗ Δ[1] ⟶ K)
    (h₁ : ι₁ ≫ D = 𝟙 K) (hW : W.unionProd Λ[1, 0] ≤ W.preimage D) {pW : (W : SSet.{u}) ⟶ X}
    (h : W.ι ≫ p = pW) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (coneFibreMap x W.ι h) := by
  subst h
  intro A₀ B i hi
  have : Mono i := hi
  refine ⟨fun {f g} sq ↦ ?_⟩
  let A := Subcomplex.range i
  let e : A₀ ⟶ (A : SSet.{u}) := Subcomplex.toRange i
  let f' : (A : SSet.{u}) ⟶ coneSpace p := inv e ≫ f ≫ (coneFibre p x).ι
  let g' : B ⟶ coneSpace (W.ι ≫ p) := g ≫ (coneFibre (W.ι ≫ p) x).ι
  have hs : f' ≫ coneRestrict W.ι rfl = A.ι ≫ g' := by
    simp only [f', g', Category.assoc, IsIso.inv_comp_eq]
    rw [← coneFibreMap_ι, reassoc_of% sq.w, ← Category.assoc e, Subcomplex.toRange_ι]
  let F : B ⟶ X := g' ≫ pullback.snd _ _
  have hF : A.ι ≫ F = f' ≫ pullback.snd _ _ := by
    rw [← coneRestrict_snd W.ι (p := p) rfl, reassoc_of% hs]
  obtain ⟨k, hk₁, hk₂⟩ := exists_desc_unionProd_cylinder A W (coneSpaceCylinder g')
    (coneSpaceCylinder f') (by
      rw [← coneSpaceCylinder_comp, ← coneSpaceCylinder_comp_coneRestrict W.ι rfl, hs])
  have k₀ : ι₀ ≫ k = (A.unionProd W).ι ≫ fst _ _ ≫ F := by
    refine (Subcomplex.unionProd.isPushout A W).hom_ext ?_ ?_
    · rw [← ι₀_comp_assoc, hk₁, ι₀_coneSpaceCylinder, Subcomplex.unionProd.ι₁_ι_assoc,
        whiskerLeft_fst_assoc]
    · rw [← ι₀_comp_assoc, hk₂, ι₀_coneSpaceCylinder, Subcomplex.unionProd.ι₂_ι_assoc,
        whiskerRight_fst_assoc, hF]
  have k₁ : ι₁ ≫ k = (A.unionProd W).ι ≫ snd _ _ ≫ p := by
    refine (Subcomplex.unionProd.isPushout A W).hom_ext ?_ ?_
    · rw [← ι₁_comp_assoc, hk₁, ι₁_coneSpaceCylinder, Subcomplex.unionProd.ι₁_ι_assoc,
        whiskerLeft_snd_assoc]
    · rw [← ι₁_comp_assoc, hk₂, ι₁_coneSpaceCylinder, Subcomplex.unionProd.ι₂_ι_assoc,
        whiskerRight_snd_assoc]
  obtain ⟨G, hG₀, hG₁, hG⟩ :=
    exists_coconeExtension_of_deformation_from D A W h₁ hW F p k k₀ k₁
  obtain ⟨l, hl, hlF⟩ := exists_coneSpaceCylinder_eq G F hG₀ hG₁
  have hlA : A.ι ≫ l = f' := by
    refine coneSpace_hom_ext_cylinder ?_ ?_
    · rw [coneSpaceCylinder_comp, hl, ← hk₂, ← hG, ← comp_whiskerRight_assoc,
        Subcomplex.unionProd.ι₂_ι]
    · rw [Category.assoc, hlF, hF]
  refine ⟨⟨⟨Subcomplex.lift l (range_le_coneFibre _ (hlF.trans (comp_coneFibre_ι_snd g))),
    ?_, ?_⟩⟩⟩
  · refine (cancel_mono (coneFibre p x).ι).1 ?_
    rw [Category.assoc, Subcomplex.lift_ι, ← Subcomplex.toRange_ι i, Category.assoc, hlA]
    exact IsIso.hom_inv_id_assoc e _
  · refine (cancel_mono (coneFibre (W.ι ≫ p) x).ι).1 ?_
    rw [Category.assoc, coneFibreMap_ι, Subcomplex.lift_ι_assoc]
    refine coneSpace_hom_ext_cylinder ?_ ?_
    · rw [coneSpaceCylinder_comp_coneRestrict, hl]
      refine Eq.trans ?_ hk₁
      rw [← hG, ← comp_whiskerRight_assoc, Subcomplex.unionProd.ι₁_ι]
    · rw [Category.assoc, coneRestrict_snd, hlF]

omit [Quasicategory X] in
/-- The cones over a pushout of shapes are the pairs of cones over the parts that agree. -/
theorem isPullback_coneFibreMap {L A B : SSet.{u}} {s : L ⟶ A} {t : L ⟶ B} {a : A ⟶ K}
    {b : B ⟶ K} (sq : IsPushout s t a b) {pA : A ⟶ X} {pB : B ⟶ X} {pL : L ⟶ X}
    (ha : a ≫ p = pA) (hb : b ≫ p = pB) (hs : s ≫ pA = pL) (ht : t ≫ pB = pL) :
    IsPullback (coneFibreMap x a ha) (coneFibreMap x b hb) (coneFibreMap x s hs)
      (coneFibreMap x t ht) := by
  have w : coneFibreMap x a ha ≫ coneFibreMap x s hs =
      coneFibreMap x b hb ≫ coneFibreMap x t ht := by
    rw [coneFibreMap_comp, coneFibreMap_comp]
    congr 1
    exact sq.w
  refine IsPullback.of_isLimit' ⟨w⟩ ?_
  have hjoint : ∀ {Z : SSet.{u}} (φ ψ : Z ⟶ coneFibre p x),
      φ ≫ coneFibreMap x a ha = ψ ≫ coneFibreMap x a ha →
      φ ≫ coneFibreMap x b hb = ψ ≫ coneFibreMap x b hb → φ = ψ := by
    intro Z φ ψ h₁ h₂
    rw [← cancel_mono (coneFibre p x).ι]
    refine coneSpace_hom_ext_cylinder (((sq.map (tensorLeft Z)).map
      (tensorRight (Δ[1] : SSet.{u}))).hom_ext ?_ ?_) ?_
    · change (Z ◁ a) ▷ Δ[1] ≫ _ = (Z ◁ a) ▷ Δ[1] ≫ _
      rw [← coneSpaceCylinder_comp_coneRestrict a ha, ← coneSpaceCylinder_comp_coneRestrict a ha,
        Category.assoc, Category.assoc, ← coneFibreMap_ι, reassoc_of% h₁]
    · change (Z ◁ b) ▷ Δ[1] ≫ _ = (Z ◁ b) ▷ Δ[1] ≫ _
      rw [← coneSpaceCylinder_comp_coneRestrict b hb, ← coneSpaceCylinder_comp_coneRestrict b hb,
        Category.assoc, Category.assoc, ← coneFibreMap_ι, reassoc_of% h₂]
    · rw [comp_coneFibre_ι_snd, comp_coneFibre_ι_snd]
  have hex : ∀ {Z : SSet.{u}} (φA : Z ⟶ coneFibre pA x) (φB : Z ⟶ coneFibre pB x),
      φA ≫ coneFibreMap x s hs = φB ≫ coneFibreMap x t ht →
      ∃ φ : Z ⟶ coneFibre p x, φ ≫ coneFibreMap x a ha = φA ∧ φ ≫ coneFibreMap x b hb = φB := by
    intro Z φA φB h
    let gA := φA ≫ (coneFibre pA x).ι
    let gB := φB ≫ (coneFibre pB x).ι
    have h' := congrArg (fun f ↦ coneSpaceCylinder (f ≫ (coneFibre pL x).ι)) h
    simp only [Category.assoc, coneFibreMap_ι] at h'
    rw [← Category.assoc φA, ← Category.assoc φB, coneSpaceCylinder_comp_coneRestrict,
      coneSpaceCylinder_comp_coneRestrict] at h'
    have hT := (sq.map (tensorLeft Z)).map (tensorRight (Δ[1] : SSet.{u}))
    let G : (Z ⊗ K) ⊗ Δ[1] ⟶ X := hT.desc (coneSpaceCylinder gA) (coneSpaceCylinder gB) h'
    have hGA : (Z ◁ a) ▷ Δ[1] ≫ G = coneSpaceCylinder gA := hT.inl_desc _ _ _
    have hGB : (Z ◁ b) ▷ Δ[1] ≫ G = coneSpaceCylinder gB := hT.inr_desc _ _ _
    let v := stdSimplex.isTerminalObj₀.from Z ≫ yonedaEquiv.symm x
    have h₀ : ι₀ ≫ G = fst Z K ≫ v := by
      refine (sq.map (tensorLeft Z)).hom_ext ?_ ?_
      · change Z ◁ a ≫ _ = Z ◁ a ≫ _
        rw [← ι₀_comp_assoc, hGA, ι₀_coneSpaceCylinder, whiskerLeft_fst_assoc,
          comp_coneFibre_ι_snd]
      · change Z ◁ b ≫ _ = Z ◁ b ≫ _
        rw [← ι₀_comp_assoc, hGB, ι₀_coneSpaceCylinder, whiskerLeft_fst_assoc,
          comp_coneFibre_ι_snd]
    have h₁ : ι₁ ≫ G = snd Z K ≫ p := by
      refine (sq.map (tensorLeft Z)).hom_ext ?_ ?_
      · change Z ◁ a ≫ _ = Z ◁ a ≫ _
        rw [← ι₁_comp_assoc, hGA, ι₁_coneSpaceCylinder, whiskerLeft_snd_assoc, ha]
      · change Z ◁ b ≫ _ = Z ◁ b ≫ _
        rw [← ι₁_comp_assoc, hGB, ι₁_coneSpaceCylinder, whiskerLeft_snd_assoc, hb]
    obtain ⟨l, hl, hlv⟩ := exists_coneSpaceCylinder_eq G v h₀ h₁
    refine ⟨Subcomplex.lift l (range_le_coneFibre _ hlv), ?_, ?_⟩
    · rw [← cancel_mono (coneFibre pA x).ι, Category.assoc, coneFibreMap_ι,
        Subcomplex.lift_ι_assoc]
      refine coneSpace_hom_ext_cylinder ?_ ?_
      · rw [coneSpaceCylinder_comp_coneRestrict, hl, hGA]
      · rw [Category.assoc, coneRestrict_snd, hlv, comp_coneFibre_ι_snd]
    · rw [← cancel_mono (coneFibre pB x).ι, Category.assoc, coneFibreMap_ι,
        Subcomplex.lift_ι_assoc]
      refine coneSpace_hom_ext_cylinder ?_ ?_
      · rw [coneSpaceCylinder_comp_coneRestrict, hl, hGB]
      · rw [Category.assoc, coneRestrict_snd, hlv, comp_coneFibre_ι_snd]
  choose lift hlA hlB using fun c : PullbackCone (coneFibreMap x s hs) (coneFibreMap x t ht) ↦
    hex c.fst c.snd c.condition
  exact PullbackCone.IsLimit.mk _ lift hlA hlB fun c m hm₁ hm₂ ↦
    hjoint m (lift c) (hm₁.trans (hlA c).symm) (hm₂.trans (hlB c).symm)

/-- Restriction along an inclusion onto a part into which the shape retracts backwards is a
trivial fibration on the cones with a given apex. -/
theorem rlp_coneFibreMap_of_deformation_range (j : K' ⟶ K) [Mono j]
    (D : K ⊗ Δ[1] ⟶ K) (h₁ : ι₁ ≫ D = 𝟙 K)
    (hW : (Subcomplex.range j).unionProd Λ[1, 0] ≤ (Subcomplex.range j).preimage D)
    (h : j ≫ p = p') :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (coneFibreMap x j h) := by
  obtain ⟨e, he, heq⟩ := exists_isIso_coneFibreMap_range x j h
  rw [heq]
  intro A B i hi
  have := rlp_coneFibreMap_of_deformation x _ D h₁ hW (p := p) rfl i hi
  infer_instance

end SSet
