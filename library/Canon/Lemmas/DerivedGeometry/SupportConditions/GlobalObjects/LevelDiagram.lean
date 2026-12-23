import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasCover
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelTransformation
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.MarkedDescent.ContravariantNerveEdges
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# The levels of a point

For a point `z` of a quasicategory whose affine has initial tuples, these tuples form a diagram
`L` on nonempty finite sets with value `z` at one point.  It maps to every diagram by a
transformation with a given component at the one point, and in the homotopy category each value
is the coproduct of copies of the one at the one point along the maps from it.  Both properties
are the universal property of the tuples.

## Main definitions and results

* `DerivedGeometry.tuplePower.IsLevelDiagram L`.
* `DerivedGeometry.tuplePower.exists_isLevelDiagram`: the levels of a point;
  `exists_levelFamily` has them with their family of initial tuples;
  `exists_isLevelDiagram_descends` adds that sections descend along them.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MapEdge (component)
open InfinityCat.MarkedPair (Descends)
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry.tuplePower

/-- The one-point set, as a vertex. -/
abbrev onePoint : (nerve SmallIndex.{u}) _⦋0⦌ := nerveEquiv.symm singleton.{u}

variable {K : SSet.{u + 1}} [Quasicategory K]

/-- A diagram with the universal properties of the levels of its value at the one-point set. -/
structure IsLevelDiagram (L : nerve SmallIndex.{u} ⟶ K) : Prop where
  /-- transformations with a given component at the one-point set -/
  exists_transformation : ∀ (y : nerve SmallIndex.{u} ⟶ K)
    (e : Edge (L.app (op ⦋0⦌) onePoint) (y.app _ onePoint)),
    ∃ (H : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ K) (h₀ : ι₀ ≫ H = L) (h₁ : ι₁ ≫ H = y),
      homMk (component H h₀ h₁ onePoint).toTruncated = homMk e.toTruncated
  /-- edges with given composites from the one-point set -/
  exists_edge : ∀ (T : SmallIndex.{u}) (y : K _⦋0⦌)
    (m : (singleton ⟶ T) → Edge (L.app (op ⦋0⦌) onePoint) y),
    ∃ g : Edge (L.app (op ⦋0⦌) (nerveEquiv.symm T)) y, ∀ θ,
      homMk ((nerve.edgeMk θ).map L).toTruncated ≫ homMk g.toTruncated = homMk (m θ).toTruncated
  /-- edges are determined by these composites -/
  homMk_ext : ∀ (T : SmallIndex.{u}) (y : K _⦋0⦌)
    (g g' : Edge (L.app (op ⦋0⦌) (nerveEquiv.symm T)) y),
    (∀ θ : singleton ⟶ T,
      homMk ((nerve.edgeMk θ).map L).toTruncated ≫ homMk g.toTruncated =
        homMk ((nerve.edgeMk θ).map L).toTruncated ≫ homMk g'.toTruncated) →
    homMk g.toTruncated = homMk g'.toTruncated

omit [Quasicategory K] in
/-- A map out of the one-point set is its value. -/
theorem singleton_hom_ext {T : SmallIndex.{u}} (θ : singleton ⟶ T) :
    θ = AsSmall.up.map (ObjectProperty.homMk (FintypeCat.homMk fun _ : PUnit.{1} =>
      (AsSmall.down.map θ).hom PUnit.unit)) := by
  apply ULift.down_injective
  ext ⟨⟩
  rfl

omit [Quasicategory K] in
/-- The edge of the identity of the affine of a point is degenerate. -/
theorem slicePointEdge_identity_edge (z : K _⦋0⦌) :
    (slicePointEdge (altSlice.coconeVertexOf (p := (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ K))
      (SSet.const z) z (SSet.comp_const _ _) (SSet.comp_const _ _))).edge = (Edge.id z).edge :=
  (congrArg SSet.yonedaEquiv (SSet.comp_const _ _)).trans
    (congrArg (fun φ => K.map φ z) (congrArg Quiver.Hom.op (Subsingleton.elim _ _)))

/-- **The levels of a point through a family of initial tuples.**  The edges of the levels are
images of edges of tuples, and sections descend along the levels, and along their restriction
through any functor with a point shift, when they descend to the points under the point. -/
theorem exists_levelFamily (z : K _⦋0⦌)
    (h : ∀ T : Index, ∃ c : ((tuplePower (altSlice.forget
      (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ K))).obj (op T.1)) _⦋0⦌, IsStronglyInitial c) :
    ∃ (c : ∀ T : Index, ((tuplePower (altSlice.forget
        (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ K))).obj (op T.1)) _⦋0⦌)
      (L : nerve SmallIndex.{u} ⟶ K), L.app _ onePoint = z ∧ IsLevelDiagram L ∧
      (∀ T, IsStronglyInitial (c T)) ∧
      (∀ T : SmallIndex.{u}, L.app (op ⦋0⦌) (nerveEquiv.symm T) =
        ((image _).app (op (AsSmall.down.obj T).1)).app _ (c (AsSmall.down.obj T))) ∧
      (∀ {T T' : SmallIndex.{u}} (θ : T ⟶ T'),
        ∃ l : Edge (c (AsSmall.down.obj T))
            (((tuplePower (altSlice.forget (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ K))).map
              (AsSmall.down.map θ).hom.op).app _ (c (AsSmall.down.obj T'))),
          L.app (op ⦋1⦌) (ComposableArrows.mk₁ θ) =
            ((image _).app (op (AsSmall.down.obj T).1)).app _ l.edge) ∧
      (∀ (T : SmallIndex.{u}) (θ : singleton ⟶ T), ∃ ω : Edge (altSlice.coconeVertexOf
          (p := (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ K)) (SSet.const z) z
          (SSet.comp_const _ _) (SSet.comp_const _ _))
          ((member _ ((AsSmall.down.map θ).hom PUnit.unit)).app _ (c (AsSmall.down.obj T))),
        (forgetEdge ω).edge = ((nerve.edgeMk θ).map L).edge) ∧
      ∀ {I : Type (u + 1)} [SmallCategory I] {e : I ⥤ SmallIndex.{u}}, HasPointShift e →
        ∀ {X S : SSet.{u + 1}} [Quasicategory S] {q : X ⟶ S}, IsCoCartesianFibration q →
        ∀ v : K ⟶ S, Descends q v (InfinityCat.fullSubcomplex K (imageVertices
          (altSlice.forget (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ K)))).ι →
          Descends q v (nerveMap e ≫ L) := by
  classical
  let f := altSlice.forget (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ K)
  have hf : leftFibrations f := altSlice.leftFibrations_forget _
  let i := altSlice.coconeVertexOf (p := (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ K))
    (SSet.const z) z (SSet.comp_const _ _) (SSet.comp_const _ _)
  let pt : Index := AsSmall.down.obj singleton.{u}
  -- the tuple of the identity
  have : Subsingleton pt.1 := inferInstanceAs (Subsingleton PUnit.{1})
  have := isIso_member (f := f) (S := pt.1) PUnit.unit
  let u₁ : ((tuplePower f).obj (op pt.1)) _⦋0⦌ :=
    ⟨(z, fun _ => i), fun _ => SSet.yonedaEquiv_const z⟩
  have hu₁ : IsStronglyInitial u₁ := (isStronglyInitial_app_iff_of_trivialFibration
    (MorphismProperty.of_isIso (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (member f (S := pt.1) PUnit.unit)) u₁).1 (HomInitial.isStronglyInitial_identity z)
  choose c₀ hc₀ using h
  let c : ∀ T : Index, ((tuplePower f).obj (op T.1)) _⦋0⦌ := Function.update c₀ pt u₁
  have hcpt : c pt = u₁ := Function.update_self _ _ _
  have hc : ∀ T, IsStronglyInitial (c T) := fun T => by
    obtain rfl | hT := eq_or_ne T pt
    · exact hcpt.symm ▸ hu₁
    · exact (congrArg IsStronglyInitial (Function.update_of_ne hT u₁ c₀)).mpr (hc₀ T)
  obtain ⟨φ, hφp, hφ⟩ := exists_powersSection c hc
  let r := relativeContravariantNerve.desc (powersImage f)
  let L := φ ≫ r
  have hL : ∀ T : SmallIndex.{u}, L.app (op ⦋0⦌) (nerveEquiv.symm T) =
      (c (AsSmall.down.obj T)).1.1 := fun T =>
    (congrArg (r.app _) (hφ T)).trans (ConcreteCategory.congr_hom (NatTrans.congr_app
      (relativeContravariantNerve.inclusion_desc (powersImage f) T) (op ⦋0⦌)) _)
  have hz : L.app _ onePoint = z := (hL _).trans (congrArg (fun p => p.1.1) hcpt)
  -- the edges from the identity to the members
  have hω : ∀ (T : SmallIndex.{u}) (θ : singleton ⟶ T),
      ∃ ω : Edge i ((c (AsSmall.down.obj T)).1.2 ((AsSmall.down.map θ).hom PUnit.unit)),
        (forgetEdge ω).edge = ((nerve.edgeMk θ).map L).edge := fun T θ => by
    obtain ⟨l, hl⟩ := relativeContravariantNerve.exists_edge_of_section hφp
      (fun S => (c (AsSmall.down.obj S) : ((powers f).obj (op S)) _⦋0⦌)) hφ (powersImage f) θ
    exact ⟨(l.map (member f (S := pt.1) PUnit.unit)).ofEq
      (congrArg (fun p => p.1.2 PUnit.unit) hcpt) rfl,
      (ConcreteCategory.congr_hom (NatTrans.congr_app (member_comp f (S := pt.1) PUnit.unit)
        (op ⦋1⦌)) l.edge).trans hl⟩
  choose ω hω using hω
  -- an edge out of a value, on the members
  have hmem : ∀ {T : SmallIndex.{u}} {y : K _⦋0⦌}
      (g : Edge (L.app (op ⦋0⦌) (nerveEquiv.symm T)) y) {t : (AsSmall.down.obj T).1}
      (θ : singleton ⟶ T) (_ : (AsSmall.down.map θ).hom PUnit.unit = t) {u : (altSlice _) _⦋0⦌}
      (a : Edge i u) (_ : f.app _ u = y),
      (∀ a' : Edge (L.app (op ⦋0⦌) onePoint) y, a'.edge = f.app _ a.edge →
        homMk ((nerve.edgeMk θ).map L).toTruncated ≫ homMk g.toTruncated =
          homMk a'.toTruncated) →
      ∃ w : Edge ((c (AsSmall.down.obj T)).1.2 t) u, f.app _ w.edge = g.edge := by
    rintro T y g t θ rfl u a hu h
    obtain ⟨τ⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2
      (h ((forgetEdge a).ofEq ((SSet.yonedaEquiv_const z).trans hz.symm) hu) rfl)
    obtain ⟨s, hs₂, hs₁, hs⟩ := hf.exists_triangle (ω T θ).edge a.edge τ.simplex
      ((ω T θ).src_eq.trans a.src_eq.symm) (τ.d₂.trans (hω T θ).symm) τ.d₁
    refine ⟨Edge.mk ((altSlice _).δ 0 s) ?_ ?_, ?_⟩
    · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) s).symm.trans
        ((congrArg ((altSlice _).δ 0) hs₂).trans (ω T θ).tgt_eq)
    · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl s).symm.trans
        ((congrArg ((altSlice _).δ 0) hs₁).trans a.tgt_eq)
    · change f.app _ ((altSlice _).δ 0 s) = _
      rw [δ_naturality_apply, hs, τ.d₀]
  have hspe := slicePointEdge_identity_edge z
  have hidz : (slicePointEdge i).edge = (Edge.id (L.app (op ⦋0⦌) onePoint)).edge :=
    hspe.trans (congrArg (fun v => (Edge.id v).edge) hz.symm)
  -- the class of an edge from the identity
  have hcls : ∀ {u : (altSlice _) _⦋0⦌} (a : Edge i u) {y : K _⦋0⦌}
      (a' b : Edge (L.app (op ⦋0⦌) onePoint) y), a'.edge = (forgetEdge a).edge →
      b.edge = (slicePointEdge u).edge → homMk a'.toTruncated = homMk b.toTruncated := by
    intro u a y a' b ha hb
    obtain ⟨t⟩ := nonempty_compStruct_slicePointEdge a
    exact (Category.id_comp _).symm.trans
      ((congrArg (· ≫ _) (SSet.Truncated.HomotopyCategory.homMk_id _).symm).trans
        ((TwoCells.nonempty_compStruct_iff (Edge.id _) a' b).1 ⟨t.ofEq hidz ha.symm hb.symm⟩))
  refine ⟨c, L, hz, ⟨fun y e => ?_, fun T y m => ?_, fun T y g g' hg => ?_⟩, hc, hL,
    fun {T T'} θ => ?_, fun T θ => ⟨ω T θ, hω T θ⟩, fun {I} _ {e} he {X S} _ {q} hq v hW =>
      descends_restrict_section hq v hf he c hc hφp hφ hW⟩
  · obtain ⟨u₀, hu₀, he⟩ := exists_slicePointEdge_eq (e.ofEq hz rfl)
    obtain ⟨σ, hσ, hσ₀⟩ := exists_members_lift hf y u₀ hu₀
    obtain ⟨H, h₀, h₁, hH⟩ := exists_transformation_of_section c hc hφp hφ y σ hσ
    obtain ⟨E, hE⟩ := hH singleton.{u}
    let a : Edge i u₀ := (E.map (member f (S := pt.1) PUnit.unit)).ofEq
      (congrArg (fun p => p.1.2 PUnit.unit) hcpt) hσ₀
    exact ⟨H, h₀, h₁, hcls a _ e
      (((ConcreteCategory.congr_hom (NatTrans.congr_app (member_comp f (S := pt.1) PUnit.unit)
        (op ⦋1⦌)) E.edge).trans hE)).symm he.symm⟩
  · let cT : ((powers f).obj (op T)) _⦋0⦌ := c (AsSmall.down.obj T)
    choose u hu hue using fun θ => exists_slicePointEdge_eq ((m θ).ofEq hz rfl)
    let up (t : (AsSmall.down.obj T).1) : singleton ⟶ T :=
      AsSmall.up.map (ObjectProperty.homMk (FintypeCat.homMk fun _ : PUnit.{1} => t))
    let Y : ((powers f).obj (op T)) _⦋0⦌ := ⟨(y, fun t => u (up t)), fun t => hu _⟩
    obtain ⟨G⟩ := (hc (AsSmall.down.obj T)).nonempty_edge Y
    refine ⟨(G.map ((powersImage f).app (op T))).ofEq (hL T).symm rfl, fun θ => ?_⟩
    -- the composite is under the member
    let t := (AsSmall.down.map θ).hom PUnit.unit
    let w : Edge ((c (AsSmall.down.obj T)).1.2 t) (u θ) :=
      (G.map (member f t)).ofEq rfl (congrArg u (singleton_hom_ext θ).symm)
    obtain ⟨t₁⟩ := nonempty_compStruct_slicePointEdge (ω T θ)
    obtain ⟨t₂⟩ := nonempty_compStruct_slicePointEdge w
    have hfw : (forgetEdge w).edge = ((powersImage f).app (op T)).app _ G.edge :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (member_comp f t) (op ⦋1⦌)) G.edge
    let mm : Edge (L.app (op ⦋0⦌) onePoint) (L.app (op ⦋0⦌) (nerveEquiv.symm T)) :=
      (slicePointEdge ((c (AsSmall.down.obj T)).1.2 t)).ofEq hz.symm
        (((c (AsSmall.down.obj T)).2 t).trans (hL T).symm)
    let gT : Edge (L.app (op ⦋0⦌) (nerveEquiv.symm T)) y :=
      (G.map ((powersImage f).app (op T))).ofEq (hL T).symm rfl
    have h₁ : homMk ((nerve.edgeMk θ).map L).toTruncated = homMk mm.toTruncated :=
      hcls (ω T θ) ((nerve.edgeMk θ).map L) mm (hω T θ).symm rfl
    exact (congrArg (· ≫ homMk gT.toTruncated) h₁).trans
      ((TwoCells.nonempty_compStruct_iff mm gT (m θ)).1 ⟨t₂.ofEq rfl hfw (hue θ)⟩)
  · obtain ⟨C⟩ : Nonempty (Edge.CompStruct g (Edge.id _) g') := by
      let cT : ((powers f).obj (op T)) _⦋0⦌ := c (AsSmall.down.obj T)
      -- the pushes of the members along one of the edges
      have key : ∀ t : (AsSmall.down.obj T).1, ∃ (u : (altSlice _) _⦋0⦌) (_ : f.app _ u = y)
          (w w' : Edge (cT.1.2 t) u), f.app _ w.edge = g.edge ∧ f.app _ w'.edge = g'.edge := by
        intro t
        let θ : singleton.{u} ⟶ T := AsSmall.up.map
          (ObjectProperty.homMk (FintypeCat.homMk fun _ : PUnit.{1} => t))
        obtain ⟨b, hb⟩ := TwoCells.exists_homMk_eq
          (homMk ((nerve.edgeMk θ).map L).toTruncated ≫ homMk g.toTruncated)
        obtain ⟨u, a, hu, ha⟩ := hf.exists_edge_lift i
          (b.ofEq (hz.trans (SSet.yonedaEquiv_const z).symm) rfl)
        have eq : ∀ a' : Edge (L.app (op ⦋0⦌) onePoint) y, a'.edge = f.app _ a.edge → a' = b :=
          fun a' h => Edge.ext (h.trans ha)
        obtain ⟨w, hw⟩ := hmem g θ rfl a hu fun a' h => (eq a' h).symm ▸ hb.symm
        obtain ⟨w', hw'⟩ := hmem g' θ rfl a hu fun a' h =>
          (eq a' h).symm ▸ ((hg θ).symm.trans hb.symm)
        exact ⟨u, hu, w, w', hw, hw'⟩
      choose u hu w w' hw hw' using key
      let Y : ((powers f).obj (op T)) _⦋0⦌ := ⟨(y, u), hu⟩
      let p : ((powers f).obj (op T)) _⦋1⦌ := ⟨(g.edge, fun t => (w t).edge), hw⟩
      let p' : ((powers f).obj (op T)) _⦋1⦌ := ⟨(g'.edge, fun t => (w' t).edge), hw'⟩
      let G : Edge cT Y := Edge.mk p
        (tuplePower.ext f (g.src_eq.trans (hL T)) fun t => (w t).src_eq)
        (tuplePower.ext f g.tgt_eq fun t => (w t).tgt_eq)
      let G' : Edge cT Y := Edge.mk p'
        (tuplePower.ext f (g'.src_eq.trans (hL T)) fun t => (w' t).src_eq)
        (tuplePower.ext f g'.tgt_eq fun t => (w' t).tgt_eq)
      obtain ⟨t⟩ := (hc (AsSmall.down.obj T)).nonempty_compStruct G (Edge.id Y) G'
      exact ⟨(t.map ((powersImage f).app (op T))).ofEq rfl
        (congrArg Edge.edge (Edge.map_id Y _)) rfl⟩
    exact (Category.comp_id _).symm.trans
      ((congrArg (_ ≫ ·) (SSet.Truncated.HomotopyCategory.homMk_id _).symm).trans
        ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨C⟩))
  · obtain ⟨l, hl⟩ := relativeContravariantNerve.exists_edge_of_section hφp
      (fun T => (c (AsSmall.down.obj T) : ((powers f).obj (op T)) _⦋0⦌)) hφ (powersImage f) θ
    exact ⟨l, hl.symm⟩

/-- **The levels of a point, with descent.**  Sections descend along the levels when they descend
to the points under the point. -/
theorem exists_isLevelDiagram_descends (z : K _⦋0⦌)
    (h : ∀ T : Index, ∃ c : ((tuplePower (altSlice.forget
      (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ K))).obj (op T.1)) _⦋0⦌, IsStronglyInitial c) :
    ∃ L : nerve SmallIndex.{u} ⟶ K, L.app _ onePoint = z ∧ IsLevelDiagram L ∧
      (∀ T : SmallIndex.{u}, ∃ c : ((tuplePower (altSlice.forget
          (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ K))).obj (op (AsSmall.down.obj T).1)) _⦋0⦌,
        IsStronglyInitial c ∧
          ((image _).app (op (AsSmall.down.obj T).1)).app _ c =
            L.app (op ⦋0⦌) (nerveEquiv.symm T) ∧
          ∀ θ : singleton ⟶ T, ∃ ω : Edge (altSlice.coconeVertexOf
              (p := (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ K)) (SSet.const z) z
              (SSet.comp_const _ _) (SSet.comp_const _ _))
              ((member _ ((AsSmall.down.map θ).hom PUnit.unit)).app _ c),
            (forgetEdge ω).edge = ((nerve.edgeMk θ).map L).edge) ∧
      ∀ {X S : SSet.{u + 1}} [Quasicategory S] {q : X ⟶ S}, IsCoCartesianFibration q →
        ∀ v : K ⟶ S, Descends q v (InfinityCat.fullSubcomplex K (imageVertices
          (altSlice.forget (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ K)))).ι → Descends q v L :=
  let ⟨_, L, hz, hL, hc, hc₁, _, hω, hd⟩ := exists_levelFamily z h
  ⟨L, hz, hL, fun T => ⟨_, hc _, (hc₁ T).symm, hω T⟩,
    fun hq v hW => hd hasPointShift_id hq v hW⟩

/-- **The levels of a point.** -/
theorem exists_isLevelDiagram (z : K _⦋0⦌)
    (h : ∀ T : Index, ∃ c : ((tuplePower (altSlice.forget
      (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ K))).obj (op T.1)) _⦋0⦌, IsStronglyInitial c) :
    ∃ L : nerve SmallIndex.{u} ⟶ K, L.app _ onePoint = z ∧ IsLevelDiagram L ∧
      ∀ T : SmallIndex.{u}, ∃ c : ((tuplePower (altSlice.forget
          (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ K))).obj (op (AsSmall.down.obj T).1)) _⦋0⦌,
        IsStronglyInitial c ∧
          ((image _).app (op (AsSmall.down.obj T).1)).app _ c =
            L.app (op ⦋0⦌) (nerveEquiv.symm T) ∧
          ∀ θ : singleton ⟶ T, ∃ ω : Edge (altSlice.coconeVertexOf
              (p := (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ K)) (SSet.const z) z
              (SSet.comp_const _ _) (SSet.comp_const _ _))
              ((member _ ((AsSmall.down.map θ).hom PUnit.unit)).app _ c),
            (forgetEdge ω).edge = ((nerve.edgeMk θ).map L).edge :=
  let ⟨L, hz, hL, hc, _⟩ := exists_isLevelDiagram_descends z h
  ⟨L, hz, hL, hc⟩

end DerivedGeometry.tuplePower
