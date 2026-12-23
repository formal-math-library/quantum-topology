/-
Tests of the localisation relative to a base.
-/
import Canon.InfinityCat.RelativeLocalization
import Canon.InfinityCat.Equivalence.Sanity
import Canon.Lemmas.FurtherTheory.RelativeLocalization.Extension
import Canon.Lemmas.FurtherTheory.RelativeLocalization.Vertices
import Canon.Lemmas.InfinityCat.ArrowCollapse
import Canon.Lemmas.InfinityCat.CatTransfer.WeakEquivalence
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison
import Canon.Lemmas.InfinityCat.RelativeLocalization.FibreLift
import Canon.Lemmas.InfinityCat.RelativeLocalization.ToBase
import Canon.Lemmas.InfinityCat.SegalOfLocalization

/-!
# Tests of the localisation relative to a base

The localisation is an inner fibration over the base through which the given map factors, the
chosen edges over degenerate edges become invertible in it, it is a quasicategory when the base
is one, and a map over the base to an inner fibration in which those edges have coherent
inverses over the base extends to it.

It has the universal property in full.  Over every base, restriction along the unit is a trivial
fibration onto the maps over the base that invert the vertical edges of the class: families of
maps extend relative to any part where an extension is given, and extensions are unique up to
equivalence over the base.  Over a quasicategory the unit is a localisation at the vertical edges
in the sense of fully faithful restriction with the expected image; over a point it is `C[W⁻¹]`,
equivalent to every other localisation at `W`.  It does not depend on the inner anodyne
replacement chosen, up to equivalence over the base.

The unit is bijective on vertices, it is an equivalence when the chosen edges are invertible
already, and the localisation of the walking arrow at all edges is equivalent to the point.

On each fibre the unit is the localisation of that fibre when the map to the base has strongly
cocartesian lifts whose transport keeps the class; an example shows that it is not in general.
-/

namespace InfinityCat.RelativeLocalizationSanity

universe u

open CategoryTheory SSet Simplicial Limits Opposite MonoidalCategory CartesianMonoidalCategory

variable {C S : SSet.{u}} (q : C ⟶ S) (W : Set (C _⦋1⦌))

/-- The map to the base is an inner fibration. -/
theorem innerFibration_toBase :
    innerHornInclusions.{u}.rlp (relativeLocalization.toBase q W) :=
  (relativeLocalizationData q W).hp

/-- The map of `C` to its localisation lies over the base. -/
theorem unit_toBase : relativeLocalization.unit q W ≫ relativeLocalization.toBase q W = q := by
  refine (Category.assoc _ _ _).trans
    ((congrArg (pushout.inl _ _ ≫ ·) (relativeLocalizationData q W).fac).trans ?_)
  exact pushout.inl_desc _ _ _

/-- An edge of `W` over a degenerate edge becomes invertible. -/
theorem isInvertibleEdge_unit {e : C _⦋1⦌} (he : e ∈ W)
    (hv : q.app _ e = S.σ 0 (q.app _ (C.δ 1 e))) :
    IsInvertibleEdge (Edge.mk' ((relativeLocalization.unit q W).app _ e)) := by
  let g : coherentIso.{u} ⟶ relativeLocalization q W :=
    Sigma.ι (fun _ : VerticalEdge q W => (coherentIso.{u} : SSet.{u})) ⟨e, he, hv⟩ ≫
      pushout.inr (verticalEdges q W) (intervalsToIsos q W) ≫ (relativeLocalizationData q W).i
  refine EquivalenceSanity.isInvertibleEdge_of_invStruct
    (coherentIso.invStructOfEqMapHom (g := g) ?_)
  have h : SSet.yonedaEquiv.symm e ≫ relativeLocalization.unit q W =
      SSet.yonedaEquiv.symm coherentIso.hom.edge ≫ g := by
    have h₁ : SSet.yonedaEquiv.symm e =
        Sigma.ι (fun _ : VerticalEdge q W => (Δ[1] : SSet.{u})) ⟨e, he, hv⟩ ≫
          verticalEdges q W := by
      rw [verticalEdges, Sigma.ι_desc]
    have h₂ : SSet.yonedaEquiv.symm coherentIso.hom.edge ≫
        Sigma.ι (fun _ : VerticalEdge q W => (coherentIso.{u} : SSet.{u})) ⟨e, he, hv⟩ =
        Sigma.ι (fun _ : VerticalEdge q W => (Δ[1] : SSet.{u})) ⟨e, he, hv⟩ ≫
          intervalsToIsos q W := by
      rw [intervalsToIsos, Limits.Sigma.ι_map]
    simp only [relativeLocalization.unit, g]
    rw [h₁, reassoc_of% h₂, Category.assoc]
    exact congrArg (Sigma.ι (fun _ : VerticalEdge q W => (Δ[1] : SSet.{u})) ⟨e, he, hv⟩ ≫ ·)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (relativeLocalizationData q W).i)
        pushout.condition).trans (Category.assoc _ _ _)))
  have h' := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply] at h'
  exact h'

/-- Over a quasicategory the localisation is a quasicategory. -/
theorem quasicategory [Quasicategory S] : Quasicategory (relativeLocalization q W) :=
  have : InnerFibration (relativeLocalization.toBase q W) := ⟨innerFibration_toBase q W⟩
  quasicategory_of_innerFibration (relativeLocalization.toBase q W)

/-- A map over the base to an inner fibration that sends the edges to be inverted to coherent
isomorphisms over the base extends to the localisation. -/
theorem exists_extension {E : SSet.{u}} (p : E ⟶ S) (hp : innerHornInclusions.{u}.rlp p)
    (G : C ⟶ E) (hG : G ≫ p = q)
    (h : ∀ e : VerticalEdge q W, ∃ g : coherentIso.{u} ⟶ E,
      SSet.yonedaEquiv.symm coherentIso.hom.edge ≫ g = SSet.yonedaEquiv.symm e.1 ≫ G ∧
        g ≫ p = SSet.const (q.app _ (C.δ 1 e.1))) :
    ∃ H : relativeLocalization q W ⟶ E,
      relativeLocalization.unit q W ≫ H = G ∧ H ≫ p = relativeLocalization.toBase q W := by
  choose g hg hgp using h
  let H₀ : withInverses q W ⟶ E := pushout.desc G (Sigma.desc g) (by
    refine Sigma.hom_ext _ _ fun e => ?_
    rw [verticalEdges, intervalsToIsos, Sigma.ι_desc_assoc, Limits.Sigma.ι_map_assoc,
      Sigma.ι_desc, hg])
  have sq : CommSq H₀ (relativeLocalizationData q W).i p (relativeLocalization.toBase q W) := ⟨by
    refine Eq.trans ?_ (relativeLocalizationData q W).fac.symm
    refine pushout.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).symm.trans ?_
      rw [pushout.inl_desc, hG]
      exact (pushout.inl_desc _ _ _).symm
    · simp only [H₀, withInverses.toBase, pushout.inr_desc, pushout.inr_desc_assoc]
      refine Sigma.hom_ext _ _ fun e => ?_
      rw [isosToBase, Sigma.ι_desc_assoc, Sigma.ι_desc, hgp]⟩
  let _ : HasLiftingProperty (relativeLocalizationData q W).i p :=
    (relativeLocalizationData q W).hi p hp
  have hl : sq.HasLift := HasLiftingProperty.sq_hasLift sq
  exact ⟨@CommSq.lift _ _ _ _ _ _ _ _ _ _ sq hl, (Category.assoc _ _ _).trans
    ((congrArg (pushout.inl _ _ ≫ ·) (@CommSq.fac_left _ _ _ _ _ _ _ _ _ _ sq hl)).trans
      (pushout.inl_desc _ _ _)), @CommSq.fac_right _ _ _ _ _ _ _ _ _ _ sq hl⟩


/-! ### The objects -/

/-- The localisation has the objects of `C`: the unit is bijective on vertices. -/
theorem bijective_unit_zero :
    Function.Bijective ((relativeLocalization.unit q W).app (op ⦋0⦌)) :=
  FurtherTheory.RelativeLocalization.bijective_unit_app_zero q W

/-! ### The universal property over any base -/

/-- Restriction along the unit is a trivial fibration from the maps over the base out of the
localisation onto those out of `C` that invert the vertical edges of `W`: for a simplicial subset
`K₀` of `K`, a family indexed by `K` of maps out of `C` with such values, extended to the
localisation over `K₀`, extends over `K`. -/
theorem exists_extension_relative {E K : SSet.{u}} (p : E ⟶ S) [InnerFibration p]
    (K₀ : K.Subcomplex) (U : relativeLocalization q W ⊗ (K₀ : SSet.{u}) ⟶ E) (V : C ⊗ K ⟶ E)
    (hUV : relativeLocalization.unit q W ▷ (K₀ : SSet.{u}) ≫ U = C ◁ K₀.ι ≫ V)
    (hU : U ≫ p = fst _ _ ≫ relativeLocalization.toBase q W) (hV : V ≫ p = fst _ _ ≫ q)
    (hinv : ∀ e ∈ W, q.app _ e = S.σ 0 (q.app _ (C.δ 1 e)) → ∀ k : K _⦋0⦌,
      IsInvertibleEdge (Edge.mk' (V.app _ (e, K.σ 0 k)))) :
    ∃ H : relativeLocalization q W ⊗ K ⟶ E, relativeLocalization q W ◁ K₀.ι ≫ H = U ∧
      relativeLocalization.unit q W ▷ K ≫ H = V ∧
        H ≫ p = fst _ _ ≫ relativeLocalization.toBase q W :=
  FurtherTheory.RelativeLocalization.exists_extension_rel q W p K₀ U V hUV hU hV
    fun e he => hinv e he.1 he.2

/-- A map over the base to an inner fibration extends to the localisation exactly when it sends
the vertical edges of `W` to invertible edges. -/
theorem exists_extension_iff {E : SSet.{u}} (p : E ⟶ S) [InnerFibration p] (G : C ⟶ E)
    (hG : G ≫ p = q) :
    (∃ H : relativeLocalization q W ⟶ E,
      relativeLocalization.unit q W ≫ H = G ∧ H ≫ p = relativeLocalization.toBase q W) ↔
    ∀ e ∈ W, q.app _ e = S.σ 0 (q.app _ (C.δ 1 e)) →
      IsInvertibleEdge (Edge.mk' (G.app _ e)) := by
  constructor
  · rintro ⟨H, rfl, -⟩ e he hv
    exact EquivalenceSanity.isInvertibleEdge_of_edge_eq (by rfl)
      (EquivalenceSanity.isInvertibleEdge_map (isInvertibleEdge_unit q W he hv) H)
  · intro h
    let U : relativeLocalization q W ⊗ ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ E :=
      { app := fun d => TypeCat.ofHom fun x => x.2.2.elim
        naturality := fun d d' f => by
          ext x
          exact x.2.2.elim }
    obtain ⟨H, -, hH, hHp⟩ := exists_extension_relative q W p ⊥ U (fst C Δ[0] ≫ G)
      (by ext d x; exact x.2.2.elim) (by ext d x; exact x.2.2.elim)
      (by rw [Category.assoc, hG]) fun e he hv k => h e he hv
    refine ⟨lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ H, ?_, ?_⟩
    · calc _ = lift (𝟙 C) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
            relativeLocalization.unit q W ▷ Δ[0] ≫ H := by
            rw [lift_whiskerRight_assoc, Category.id_comp, ← Category.assoc, comp_lift,
              Category.comp_id, SSet.stdSimplex.isTerminalObj₀.comp_from]
        _ = G := by rw [hH, lift_fst_assoc, Category.id_comp]
    · rw [Category.assoc, hHp, lift_fst_assoc, Category.id_comp]

/-- Two maps over the base out of the localisation with the same restriction along the unit are
equivalent over the base. -/
theorem areNaturallyEquivalentOver_of_unit_comp {E : SSet.{u}} (p : E ⟶ S) [InnerFibration p]
    {f g : relativeLocalization q W ⟶ E} (hf : f ≫ p = relativeLocalization.toBase q W)
    (hg : g ≫ p = relativeLocalization.toBase q W)
    (h : relativeLocalization.unit q W ≫ f = relativeLocalization.unit q W ≫ g) :
    AreNaturallyEquivalentOver p f g := by
  let U : relativeLocalization q W ⊗ (∂Δ[1] : SSet.{u}) ⟶ E :=
    (β_ _ _).hom ≫ SSet.HomSpaceKan.ends f g
  obtain ⟨H, hH₁, hH₂, hHp⟩ := exists_extension_relative q W p ∂Δ[1] U
    (fst C Δ[1] ≫ relativeLocalization.unit q W ≫ f) (by
      ext m ⟨a, t⟩
      change (if stdSimplex.asOrderHom t.1 0 = 0 then f.app m _ else g.app m _) = _
      split_ifs
      · rfl
      · exact congrArg (fun φ : C ⟶ E => φ.app m a) h.symm) (by
      ext m ⟨a, t⟩
      change p.app m (if stdSimplex.asOrderHom t.1 0 = 0 then f.app m a else g.app m a) = _
      split_ifs
      · exact congrArg (fun φ : relativeLocalization q W ⟶ S => φ.app m a) hf
      · exact congrArg (fun φ : relativeLocalization q W ⟶ S => φ.app m a) hg)
    (by rw [Category.assoc, Category.assoc, hf, unit_toBase]) fun e he hv k =>
      EquivalenceSanity.isInvertibleEdge_of_edge_eq (by rfl)
        (EquivalenceSanity.isInvertibleEdge_map (isInvertibleEdge_unit q W he hv) f)
  have hmem : ∀ a : Fin 2, (stdSimplex.obj₀Equiv.symm a : (Δ[1] : SSet.{u}) _⦋0⦌) ∈
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := fun a => by
    rw [boundary_obj_eq_univ 0 1]
    exact Set.mem_univ _
  refine areNaturallyEquivalentOver_of_transformation H ?_ ?_ (by rw [hHp, hf]) fun k => ?_
  · ext m b
    refine (congrArg (fun φ => φ.app m (b, ⟨(Δ[1] : SSet.{u}).map
      (SimplexCategory.const m.unop ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0),
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (hmem 0)⟩)) hH₁).trans ?_
    change (if (0 : Fin 2) = 0 then f.app m b else g.app m b) = f.app m b
    exact if_pos rfl
  · ext m b
    refine (congrArg (fun φ => φ.app m (b, ⟨(Δ[1] : SSet.{u}).map
      (SimplexCategory.const m.unop ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 1),
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (hmem 1)⟩)) hH₁).trans ?_
    change (if (1 : Fin 2) = 0 then f.app m b else g.app m b) = g.app m b
    exact if_neg (by decide)
  · obtain ⟨a, rfl⟩ := (bijective_unit_zero q W).2 k
    refine EquivalenceSanity.isInvertibleEdge_of_edge_eq
      (f := Edge.id ((relativeLocalization.unit q W ≫ f).app _ a)) ?_
      (EquivalenceSanity.isInvertibleEdge_id _)
    refine (component_fst_comp (relativeLocalization.unit q W ≫ f) a).symm.trans
      (congrArg SSet.yonedaEquiv ?_)
    rw [← hH₂, lift_whiskerRight_assoc, const_comp]

/-- The localisation does not depend on the replacement: any factorisation of the map to the base
by an inner anodyne map and an inner fibration gives an equivalent one over the base. -/
theorem exists_isEquivalenceOver_replacement
    (F : MorphismProperty.MapFactorizationData innerHornInclusions.{u}.rlp.llp
      innerHornInclusions.{u}.rlp (withInverses.toBase q W)) :
    ∃ T : relativeLocalization q W ⟶ F.Z,
      IsEquivalenceOver (relativeLocalization.toBase q W) F.p T ∧
        relativeLocalization.unit q W ≫ T = pushout.inl _ _ ≫ F.i := by
  obtain ⟨T, hi, hT⟩ :=
    FurtherTheory.RelativeLocalization.exists_isEquivalenceOver_of_factorization q W F
  exact ⟨T, hT, (Category.assoc _ _ _).trans (congrArg (pushout.inl _ _ ≫ ·) hi)⟩

/-! ### Over a quasicategory and over a point -/

/-- Over a quasicategory the unit is the localisation of `C` at the vertical edges of `W`:
restriction along it is fully faithful, with image the maps that invert these edges. -/
theorem isLocalizationAt_unit [Quasicategory S] :
    IsLocalizationAt (fun e => e ∈ W ∧ q.app _ e = S.σ 0 (q.app _ (C.δ 1 e)))
      (relativeLocalization.unit q W) :=
  isLocalizationAt_relativeLocalization_unit q W

/-- The point is a quasicategory. -/
theorem quasicategory_point : Quasicategory (⊤_ SSet.{u}) := by
  rw [quasicategory_iff_innerFibration, innerFibration_iff,
    Subsingleton.elim (terminal.from (⊤_ SSet.{u})) (𝟙 _)]
  exact innerFibrations.id_mem _

/-- Over a point the unit is the localisation of `C` at all of `W`. -/
theorem isLocalizationAt_unit_point :
    IsLocalizationAt (fun e => e ∈ W) (relativeLocalization.unit (terminal.from C) W) := by
  have := quasicategory_point.{u}
  have h : (fun e => e ∈ W) = fun e => e ∈ W ∧ (terminal.from C).app _ e =
      (⊤_ SSet.{u}).σ 0 ((terminal.from C).app _ (C.δ 1 e)) := funext fun e =>
    propext ⟨fun he => ⟨he, SSet.yonedaEquiv.symm.injective (terminal.hom_ext _ _)⟩, And.left⟩
  rw [h]
  exact isLocalizationAt_unit (terminal.from C) W

/-- Over a point it is `C[W⁻¹]`: every localisation of `C` at `W` is equivalent to it under
`C`. -/
theorem exists_isEquivalence_localisation [Quasicategory C] {D : SSet.{u}} [Quasicategory D]
    {l : C ⟶ D} (hl : IsLocalizationAt (fun e => e ∈ W) l) :
    ∃ T : relativeLocalization (terminal.from C) W ⟶ D, IsEquivalence T ∧
      AreNaturallyEquivalent (relativeLocalization.unit (terminal.from C) W ≫ T) l := by
  have := quasicategory_point.{u}
  have := quasicategory (terminal.from C) W
  obtain ⟨T, hT, h⟩ := InfinityCat.exists_isEquivalence_of_isLocalizationAt
    (isLocalizationAt_unit_point W) hl
  exact ⟨T, hT, CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv h⟩

/-- When the chosen edges are invertible already, in particular when none is chosen, nothing
changes up to equivalence. -/
theorem exists_isEquivalence_of_invertible [Quasicategory C]
    (hW : ∀ e ∈ W, C.IsInvertibleEdge e) :
    ∃ T : relativeLocalization (terminal.from C) W ⟶ C, IsEquivalence T ∧
      AreNaturallyEquivalent (relativeLocalization.unit (terminal.from C) W ≫ T) (𝟙 C) :=
  exists_isEquivalence_localisation W (isLocalizationAt_id_of_invertible hW)

/-- The localisation of the walking arrow at all its edges is equivalent to the point. -/
theorem exists_isEquivalence_arrow :
    ∃ T : relativeLocalization (terminal.from (nerve (Fin 2))) Set.univ ⟶ nerve (Fin 1),
      IsEquivalence T := by
  obtain ⟨T, hT, -⟩ := exists_isEquivalence_localisation (C := nerve (Fin 2)) Set.univ
    (D := nerve (Fin 1)) (l := SSet.arrowToPoint) SSet.isLocalizationAt_collapse
  exact ⟨T, hT⟩

/-! ### The fibres -/

/-- When transport keeps the class, the localisation is formed fibre by fibre: let `p` be a functor
with strongly cocartesian lifts and `W` a class of morphisms over identities that contains the
isomorphisms over identities, is closed under composition and is kept by cocartesian transport.
Then on the category over each object the unit is the localisation at the morphisms in `W`. -/
theorem isLocalizationAt_fibreLift_unit {D I : Type (u + 1)} [Category.{u} D] [Category.{u} I]
    {p : D ⥤ I} (hp : ∀ (d : D) {i : I} (f : p.obj d ⟶ i),
      ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ)
    {W : MorphismProperty D} (hW : RelativeLocalization.IsStableVertical p W) (i : I) :
    IsLocalizationAt (nerveEdges (W.inverseImage Functor.Fiber.fiberInclusion))
      (RelativeLocalization.fibreLift (unit_toBase (nerveMap p) {e | nerveEdges W e}) i) := by
  have := quasicategory (nerveMap p) {e | nerveEdges W e}
  refine RelativeLocalization.isLocalizationAt_fibreLift hp hW _ ((congrArg (IsLocalizationAt ·
    (relativeLocalization.unit (nerveMap p) {e | nerveEdges W e})) ?_).mp
      (isLocalizationAt_unit _ _)) i
  refine funext fun e => propext ⟨And.left, fun he => ⟨he, ?_⟩⟩
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  simpa using (RelativeLocalization.app_mk₁_eq_σ_iff (𝟙 (nerve I)) f).2 (hW.vertical f he)

/-- In general the localisation is not formed fibre by fibre.  Over the category with two objects
`a ≅ b` let `0` and `3` lie over `b` and the other natural numbers over `a`, and invert `0 ⟶ 3`.
No edge over `a` is chosen, but over `a` there is a new edge `2 ⟶ 3 ≅ 0 ⟶ 1`, so the unit is not
the localisation of the fibre. -/
theorem exists_not_isLocalizationAt_fibreMap :
    ∃ (q : nerve ℕ ⟶ coherentIso.{0}) (W : Set ((nerve ℕ) _⦋1⦌)),
      ¬ IsLocalizationAt (fun e : (fibre q coherentIso.x₀ : SSet.{0}) _⦋1⦌ => e.1 ∈ W)
        (fibreMap (relativeLocalization.unit q W) (unit_toBase q W) coherentIso.x₀) := by
  let F : ℕ ⥤ WalkingIso.{0} := Codiscrete.functor fun n => ULift.up (n == 0 || n == 3)
  let q : nerve ℕ ⟶ coherentIso.{0} := nerveMap F
  let w : Edge (X := nerve ℕ) (nerveEquiv.symm 0) (nerveEquiv.symm 3) :=
    nerve.edgeMk (homOfLE (show (0 : ℕ) ≤ 3 by decide))
  let W : Set ((nerve ℕ) _⦋1⦌) := {w.edge}
  refine ⟨q, W, fun h => ?_⟩
  let U := relativeLocalization.unit q W
  have := quasicategory q W
  -- a simplex of the base is determined by its vertices
  have hbase : ∀ {n : ℕ} (x y : coherentIso.{0} _⦋n⦌),
      (∀ i, (x.obj i).as.down = (y.obj i).as.down) → x = y := fun x y hxy =>
    Codiscrete.equivFun.injective (funext fun i => ULift.down_injective (hxy i))
  -- the new edge
  obtain ⟨v, -, -, -⟩ : IsInvertibleEdge (w.map U) :=
    EquivalenceSanity.isInvertibleEdge_of_edge_eq (by rfl)
      (isInvertibleEdge_unit q W (e := w.edge) rfl (hbase _ _ (by decide)))
  obtain ⟨c, -⟩ := exists_compStruct
    ((nerve.edgeMk (homOfLE (show (2 : ℕ) ≤ 3 by decide))).map U) v
  obtain ⟨e, -⟩ := exists_compStruct c
    ((nerve.edgeMk (homOfLE (show (0 : ℕ) ≤ 1 by decide))).map U)
  -- it lies in the fibre
  have hfib : ∀ {n : ℕ} (x : coherentIso.{0} _⦋n⦌),
      x ∈ (Subcomplex.ofSimplex coherentIso.x₀).obj (op ⦋n⦌) ↔ ∀ i, (x.obj i).as.down = false :=
    fun {n} x => (Subcomplex.mem_ofSimplex_obj_iff _ _).trans
      ⟨by rintro ⟨f, rfl⟩ i; rfl, fun hx =>
        ⟨SimplexCategory.const ⦋n⦌ ⦋0⦌ 0, hbase _ _ fun i => (hx i).symm⟩⟩
  have hv : ∀ n : ℕ, ((relativeLocalization.toBase q W).app (op ⦋0⦌)
      (U.app (op ⦋0⦌) (nerveEquiv.symm n : (nerve ℕ) _⦋0⦌))) =
        q.app (op ⦋0⦌) (nerveEquiv.symm n : (nerve ℕ) _⦋0⦌) := fun n =>
    congrArg (fun ψ : nerve ℕ ⟶ coherentIso.{0} =>
      ψ.app (op ⦋0⦌) (nerveEquiv.symm n : (nerve ℕ) _⦋0⦌)) (unit_toBase q W)
  let x : ∀ n : ℕ, (n == 0 || n == 3) = false → (fibre q coherentIso.x₀ : SSet.{0}) _⦋0⦌ :=
    fun n hn => ⟨nerveEquiv.symm n, (hfib _).2 fun _ => hn⟩
  have he : (relativeLocalization.toBase q W).app _ e.edge ∈
      (Subcomplex.ofSimplex coherentIso.x₀).obj (op ⦋1⦌) := by
    have h₀ := (e.map (relativeLocalization.toBase q W)).src_eq.trans (hv 2)
    have h₁ := (e.map (relativeLocalization.toBase q W)).tgt_eq.trans (hv 1)
    refine (hfib _).2 fun i => ?_
    fin_cases i
    · exact congrArg (fun t : coherentIso.{0} _⦋0⦌ => (t.obj 0).as.down) h₀
    · exact congrArg (fun t : coherentIso.{0} _⦋0⦌ => (t.obj 0).as.down) h₁
  let L := fibreMap U (unit_toBase q W) coherentIso.x₀
  let e' : Edge (L.app _ (x 2 rfl)) (L.app _ (x 1 rfl)) :=
    Edge.mk ⟨e.edge, he⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
  -- no edge over `a` is chosen, so the inclusion of the fibre extends along the unit
  obtain ⟨T, hT⟩ := CobordismGeneral.Localisation.exists_extension h inferInstance
    (fibre q coherentIso.x₀).ι fun f hf => by
      have h₀ := (hfib _).1 f.2 0
      rw [show f.1 = w.edge from hf] at h₀
      exact absurd h₀ (by decide)
  have := innerFibration_of_quasicategory_nerve q
  have := quasicategory_fibre q coherentIso.x₀
  have hT' := CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv hT
  obtain ⟨a⟩ := CatTransfer.exists_edge_of_areNaturallyEquivalent hT'.symm (x 2 rfl)
  obtain ⟨b⟩ := CatTransfer.exists_edge_of_areNaturallyEquivalent hT' (x 1 rfl)
  have key := (leOfHom (nerve.homEquiv a)).trans
    ((leOfHom (nerve.homEquiv (e'.map T))).trans (leOfHom (nerve.homEquiv b)))
  exact absurd (show (2 : ℕ) ≤ 1 from key) (by decide)

/-! ### Non-examples -/

/-- An edge over a non-degenerate edge of the base is not inverted: the localisation of the nerve
of `{0 < 1}` over itself at all edges keeps the edge from `0` to `1` non-invertible. -/
theorem not_isInvertibleEdge_unit_id :
    ¬ IsInvertibleEdge (Edge.mk' ((relativeLocalization.unit (𝟙 (nerve (Fin 2))) Set.univ).app _
      (nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).edge)) := by
  intro h
  refine EquivalenceSanity.not_isInvertibleEdge_zero_one
    (EquivalenceSanity.isInvertibleEdge_of_edge_eq ?_
      (EquivalenceSanity.isInvertibleEdge_map h (relativeLocalization.toBase _ _)))
  exact congrArg (fun φ : nerve (Fin 2) ⟶ nerve (Fin 2) => φ.app _
    (nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).edge) (unit_toBase _ _)

/-- Only the chosen edges are inverted: over a point, with no edge chosen, the nerve of `{0 < 1}`
keeps its edge from `0` to `1` non-invertible. -/
theorem not_isInvertibleEdge_unit_empty :
    ¬ IsInvertibleEdge (Edge.mk' ((relativeLocalization.unit
      (terminal.from (nerve (Fin 2))) (∅ : Set ((nerve (Fin 2)) _⦋1⦌))).app _
      (nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).edge)) := by
  intro h
  obtain ⟨H, hH, -⟩ := exists_extension (terminal.from (nerve (Fin 2)))
    (∅ : Set ((nerve (Fin 2)) _⦋1⦌)) (terminal.from (nerve (Fin 2)))
    (SSet.mem_innerFibrations _) (𝟙 _) (terminal.hom_ext _ _) fun e => e.2.1.elim
  refine EquivalenceSanity.not_isInvertibleEdge_zero_one
    (EquivalenceSanity.isInvertibleEdge_of_edge_eq ?_
      (EquivalenceSanity.isInvertibleEdge_map h H))
  exact congrArg (fun φ : nerve (Fin 2) ⟶ nerve (Fin 2) => φ.app _
    (nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).edge) hH

end InfinityCat.RelativeLocalizationSanity
