/-
The triangulated surface of a cut developed into the universal cover.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Faces
import Canon.Bridge.Proofs.Manifold3.Lifted.SimplyConnected
import Canon.Bridge.Proofs.Manifold3.Lifted.StageSkeleton
import Canon.Lemmas.Combinatorics.FinePattern.DevelopedLift
import Canon.Lemmas.Combinatorics.FinePattern.SurfaceComplex
import Canon.Bridge.Proofs.Manifold3.Lifted.Deck

/-!
# The lifts of a triangulated surface

A triangulation of the surface of a cut lifts to the universal cover: there are points over the
vertices and a cocycle with values in the group so that the lifted complex along it develops onto
the lifted surfaces, sheet by sheet.  Each lifted surface is one connected, simply connected part
of it, lying on one edge of the tree.

## Main definitions and results

* `Manifold3.Pattern.LiftedSurface`: the developed triangulation.
* `Manifold3.Pattern.exists_liftedSurface`: it exists.
* `Manifold3.Pattern.LiftedSurface.plane`: the edge of the tree below a lifted vertex; constant on
  faces, equivariant, with connected fibres, and every edge carries a triangle.
-/

noncomputable section

open Set Topology Filter TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace Manifold3.Pattern

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {p : W → X} {G : Type} [Group G]
  (C : Canon.TwoSidedCut X) (deck : G ≃* Canon.deckTransformations p) {ι : Type} [Fintype ι]
  [DecidableEq ι] [DecidableEq G] (K : AbstractSimplicialComplex ι)
  (e : K.stdRealization ≃ₜ C.surface)

/-- A triangulation of the cut surface, developed into the cover. -/
structure LiftedSurface where
  /-- A point over each vertex. -/
  point : ι → W
  /-- The cocycle. -/
  shift : ι → ι → G
  /-- The points lie over the vertices. -/
  proj_point : ∀ i, p (point i) = e (K.vertex i)
  /-- It is a cocycle. -/
  isCocycle : IsCocycle (smallFaces K) shift
  /-- A vertex is not shifted against itself. -/
  shift_self : ∀ a, shift a a = 1
  /-- The lifted complex has simply connected parts. -/
  simplyConnected : IsSimplyConnectedComplex.{0, 0} (liftFaces (smallFaces K) shift)
  /-- A sheet starts at each lift of a vertex of a face. -/
  exists_sheet : ∀ s, ∀ hs : s ∈ K.faces, ∀ a ∈ s, ∀ g : G, ∃ σ : closedFace s → W,
    Continuous σ ∧
      (∀ x, p (σ x) = e ⟨x.1, AbstractSimplicialComplex.closedFace_subset_realization K hs x.2⟩) ∧
      ∀ c (hc : c ∈ s), σ (corner hc) = deck (g * shift a c) • point c
  /-- Every point over the surface is joined to a lifted vertex. -/
  exists_vertex : ∀ w, p w ∈ C.surface →
    ∃ u : G × ι, JoinedIn (p ⁻¹' C.surface) w (deck u.1 • point u.2)
  /-- Lifted vertices joined over the surface are joined by lifted edges. -/
  reflTransGen : ∀ a c : G × ι,
    JoinedIn (p ⁻¹' C.surface) (deck a.1 • point a.2) (deck c.1 • point c.2) →
      Relation.ReflTransGen (EdgeRel (liftFaces (smallFaces K) shift)) a c

/-- **The triangulated surface of a cut develops.** -/
theorem exists_liftedSurface (hp : Canon.IsUniversalCover p) [LocallyPathConnectedSpace W]
    [T2Space X] (hinj : IsPi1Injective C.surface) :
    Nonempty (LiftedSurface C deck K e) := by
  have := hp.simplyConnectedSpace
  let q : K.stdRealization → X := fun x => e x
  let E := {z : K.stdRealization × W // q z.1 = p z.2}
  let π : E → K.stdRealization := fun z => z.1.1
  let e₀ : E ≃ₜ ↥(p ⁻¹' C.surface) :=
    { toFun := fun z => ⟨z.1.2, show p z.1.2 ∈ C.surface from z.2 ▸ (e z.1.1).2⟩
      invFun := fun w => ⟨(e.symm ⟨p w, w.2⟩, w), by simp [q]⟩
      left_inv := fun z => Subtype.ext (Prod.ext (by
        simp only
        exact e.symm_apply_eq.2 (Subtype.ext z.2.symm)) rfl)
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by
        have hpc := hp.isCoveringMap.continuous
        have hes := e.symm.continuous
        exact ((hes.comp ((hpc.comp continuous_subtype_val).subtype_mk _)).prodMk
          continuous_subtype_val).subtype_mk _ }
  let act : MulAction G E :=
    { smul := fun g z => ⟨(z.1.1, deck g • z.1.2), z.2.trans ((deck g).2 _).symm⟩
      one_smul := fun z => Subtype.ext (Prod.ext rfl (by
        show deck 1 • z.1.2 = z.1.2
        rw [map_one, one_smul]))
      mul_smul := fun g h z => Subtype.ext (Prod.ext rfl (by
        show deck (g * h) • z.1.2 = deck g • deck h • z.1.2
        rw [map_mul, mul_smul])) }
  have hE : IsTorsorCover π G :=
    { isCoveringMap := hp.isCoveringMap.pullback_fst (continuous_subtype_val.comp e.continuous)
      surjective := fun x => by
        obtain ⟨w, hw⟩ := hp.surjective (q x)
        exact ⟨⟨(x, w), hw.symm⟩, rfl⟩
      continuous_smul := fun g => by
        have : Continuous fun w : W => deck g • w := (deck g).1.continuous
        exact Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
          (this.comp (continuous_snd.comp continuous_subtype_val))) _
      proj_smul := fun _ _ => rfl
      free := fun g z h => by
        have hz : (deck g : W ≃ₜ W) z.1.2 = z.1.2 := congrArg (fun u : E => u.1.2) h
        have h' : deck g = 1 := TorusTheorem.eq_one_of_smul_eq hp (t := z.1.2) hz
        exact deck.injective (h'.trans (map_one deck).symm)
      transitive := fun z z' h => by
        obtain ⟨δ, hδ⟩ := Canon.exists_deckTransformation_apply_eq hp.isCoveringMap
          (show p z'.1.2 = p z.1.2 by rw [← z.2, ← z'.2]; exact congrArg q h.symm)
        exact ⟨deck.symm δ, Subtype.ext (Prod.ext h (by
          show deck (deck.symm δ) • z.1.2 = z'.1.2
          rw [deck.apply_symm_apply]
          exact hδ))⟩ }
  obtain ⟨w₀⟩ : Nonempty W := inferInstance
  have hsc : ∀ z : E, SimplyConnectedSpace (connectedComponent z) := fun z => by
    set v := hp.pieceAt w₀ C.surface z.1.2 (e₀ z).2
    have hto : ∀ u : connectedComponent z, u.1.1.2 ∈ hp.pieceSet w₀ v := fun u =>
      C.subset_pieceSet_of_isPreconnected hp w₀
        (isPreconnected_connectedComponent.image (fun u : E => u.1.2) (by fun_prop))
        (image_subset_iff.2 fun u _ => (e₀ u).2)
        ⟨z.1.2, mem_image_of_mem _ mem_connectedComponent, (e₀ z).2, rfl⟩
        (mem_image_of_mem (fun u : E => u.1.2) u.2)
    let k : hp.pieceSet w₀ v → E := fun w => e₀.symm ⟨w, w.2.1⟩
    have hk : Continuous k := e₀.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
    have hback : ∀ w, k w ∈ connectedComponent z := fun w => by
      have := isPreconnected_iff_preconnectedSpace.1
        (hp.isPathConnected_pieceSet w₀ v).isConnected.isPreconnected
      exact (isPreconnected_range hk).subset_connectedComponent
        ⟨⟨z.1.2, (e₀ z).2, rfl⟩, e₀.symm_apply_eq.2 rfl⟩ ⟨w, rfl⟩
    let h : connectedComponent z ≃ₜ hp.pieceSet w₀ v :=
      { toFun := fun u => ⟨u.1.1.2, hto u⟩
        invFun := fun w => ⟨k w, hback w⟩
        left_inv := fun u => Subtype.ext (e₀.symm_apply_apply u.1)
        right_inv := fun _ => rfl
        continuous_toFun := ((show Continuous fun u : E => u.1.2 from
          continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _
        continuous_invFun := hk.subtype_mk _ }
    have := C.simplyConnectedSpace_pieceSet hp w₀ hinj v
    exact h.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨b, ω, hb, hω, key, hsc', hconn⟩ := hE.exists_development hsc
  refine ⟨{
    point := fun i => (b i).1.2
    shift := ω
    proj_point := fun i => by
      rw [← (b i).2]
      exact congrArg q (hb i)
    isCocycle := hω
    shift_self := fun a => by
      obtain ⟨σ, hσ, hσa⟩ := exists_isSheet hE.isCoveringMap (K.singleton_mem a) (b a) (by
        rw [hb, AbstractSimplicialComplex.coe_vertex]
        exact AbstractSimplicialComplex.single_mem_closedFace (Finset.mem_singleton_self a))
      have hσ' : σ (corner (Finset.mem_singleton_self a)) = (1 : G) • b a := by
        rw [one_smul]
        refine Eq.trans (congrArg σ (Subtype.ext ?_)) hσa
        show Pi.single a 1 = (π (b a) : ι → ℝ)
        rw [hb, AbstractSimplicialComplex.coe_vertex]
      exact (one_mul (ω a a)) ▸ hE.smul_left_inj
        ((key _ (K.singleton_mem a) σ hσ a (Finset.mem_singleton_self a) a
          (Finset.mem_singleton_self a) 1 hσ').symm.trans hσ')
    simplyConnected := hsc'
    exists_sheet := fun s hs a ha g => ?_
    exists_vertex := fun w hw => ?_
    reflTransGen := fun a c hac => ?_ }⟩
  · have hva : (π (g • b a) : ι → ℝ) = Pi.single a 1 := by
      rw [hE.proj_smul, hb, AbstractSimplicialComplex.coe_vertex]
    obtain ⟨σ, hσ, hσa⟩ := exists_isSheet hE.isCoveringMap hs (g • b a)
      (hva ▸ AbstractSimplicialComplex.single_mem_closedFace ha)
    refine ⟨fun x => (σ x).1.2,
      (continuous_snd.comp continuous_subtype_val).comp hσ.continuous, fun x => ?_,
      fun c hc => ?_⟩
    · rw [← (σ x).2]
      exact congrArg q (Subtype.ext (hσ.proj x))
    · exact congrArg (fun u : E => u.1.2) (key s hs σ hσ a ha c hc g
        ((congrArg σ (Subtype.ext hva.symm)).trans hσa))
  · let z : E := e₀.symm ⟨w, hw⟩
    obtain ⟨s, hs, hz⟩ := mem_iUnion₂.mp (π z).2
    obtain ⟨σ, hσ, hσz⟩ := exists_isSheet hE.isCoveringMap hs z hz
    obtain ⟨a, ha⟩ := (K.isRelLowerSet_faces hs).1
    obtain ⟨g, hg⟩ := hE.transitive (b a) (σ (corner ha)) (Subtype.ext (by
      rw [hb, hσ.proj, AbstractSimplicialComplex.coe_vertex]; rfl))
    have hc : IsPathConnected (closedFace (ι := ι) s) :=
      (AbstractSimplicialComplex.convex_closedFace s).isPathConnected ⟨_, hz⟩
    have := isPathConnected_iff_pathConnectedSpace.1 hc
    let δ := ((PathConnectedSpace.somePath (⟨_, hz⟩ : closedFace s) (corner ha)).map
      hσ.continuous).map (show Continuous fun u : E => u.1.2 by fun_prop)
    refine ⟨(g, a), δ.cast ?_ ?_, fun t => (e₀ (σ _)).2⟩
    · rw [hσz]
      rfl
    · exact congrArg (fun u : E => u.1.2) hg
  · obtain ⟨γ, hγ⟩ := hac
    refine hconn a c (connectedComponent_eq_iff_mem.2 ?_).symm
    let η : Path (e₀.symm ⟨deck a.1 • (b a.2).1.2, γ.source ▸ hγ 0⟩)
        (e₀.symm ⟨deck c.1 • (b c.2).1.2, γ.target ▸ hγ 1⟩) :=
      { toFun := fun t => e₀.symm ⟨γ t, hγ t⟩
        continuous_toFun := e₀.symm.continuous.comp (γ.continuous.subtype_mk _)
        source' := congrArg e₀.symm (Subtype.ext γ.source)
        target' := congrArg e₀.symm (Subtype.ext γ.target) }
    have h := (isPreconnected_range η.continuous).subset_connectedComponent ⟨0, η.source⟩
      ⟨1, η.target⟩
    convert h using 2 <;> exact (e₀.symm_apply_eq.2 rfl).symm

namespace LiftedSurface

variable {C deck K e} (S : LiftedSurface C deck K e)

/-- The point of a lifted vertex. -/
def pointAt (u : G × ι) : W := deck u.1 • S.point u.2

/-- It lies over the surface. -/
theorem pointAt_mem (S : LiftedSurface C deck K e) (u : G × ι) :
    p (S.pointAt u) ∈ C.surface := by
  rw [pointAt, show p (deck u.1 • S.point u.2) = p (S.point u.2) from (deck u.1).2 _, S.proj_point]
  exact Subtype.prop _

variable (hp : Canon.IsUniversalCover p) (w₀ : W)

/-- The lifted surface of a lifted vertex. -/
def piece (S : LiftedSurface C deck K e) (u : G × ι) : Canon.Piece (p w₀) C.surface :=
  hp.pieceAt w₀ C.surface (S.pointAt u) (S.pointAt_mem u)

/-- Its edge, from the minus side. -/
def plane (u : G × ι) : Canon.Piece (p w₀) C.surfaceᶜ × Canon.Piece (p w₀) C.surfaceᶜ :=
  (C.minus (S.piece hp w₀ u), C.plus (S.piece hp w₀ u))

/-- A lifted face lies on one lifted surface. -/
theorem piece_eq {s : Finset (G × ι)} (hs : s ∈ liftFaces (smallFaces K) S.shift) {a c : G × ι}
    (ha : a ∈ s) (hc : c ∈ s) : S.piece hp w₀ a = S.piece hp w₀ c := by
  rcases eq_or_ne a c with rfl | hne
  · rfl
  have ha' : a.2 ∈ s.image Prod.snd := Finset.mem_image_of_mem _ ha
  have hc' : c.2 ∈ s.image Prod.snd := Finset.mem_image_of_mem _ hc
  obtain ⟨σ, hσc, hσp, hσ⟩ := S.exists_sheet _ hs.1.1 a.2 ha' a.1
  have hface : IsPathConnected (closedFace (ι := ι) (s.image Prod.snd)) :=
    (AbstractSimplicialComplex.convex_closedFace _).isPathConnected ⟨_, (corner ha').2⟩
  have := isPathConnected_iff_pathConnectedSpace.1 hface
  have ea : σ (corner ha') = S.pointAt a := by
    rw [hσ a.2 ha', S.shift_self, mul_one]
    rfl
  have ec : σ (corner hc') = S.pointAt c := by
    rw [hσ c.2 hc', pointAt, (fst_of_mem_liftFaces hs ha hc hne).2]
  refine (hp.pieceAt_eq_iff w₀ _ _).2 ⟨((PathConnectedSpace.somePath (corner ha')
    (corner hc')).map hσc).cast ea.symm ec.symm, fun t => ?_⟩
  show p (σ _) ∈ C.surface
  rw [hσp]
  exact Subtype.prop _

/-- The edge is constant on lifted faces. -/
theorem isLevel_plane : IsLevel (liftFaces (smallFaces K) S.shift) (S.plane hp w₀) := by
  intro s hs a ha c hc
  rw [plane, plane, S.piece_eq hp w₀ hs ha hc]

/-- The surface of a moved vertex is the moved surface. -/
theorem piece_smul (g : G) (u : G × ι) :
    S.piece hp w₀ (g * u.1, u.2) = hp.deckLoop w₀ (deck g) • S.piece hp w₀ u := by
  have h : S.pointAt (g * u.1, u.2) = deck g • S.pointAt u := by
    rw [pointAt, map_mul, mul_smul]
    rfl
  refine Eq.trans ?_ (hp.pieceAt_deck w₀ (deck g) _ (S.pointAt_mem u) (h ▸ S.pointAt_mem _))
  show hp.pieceAt w₀ C.surface _ _ = _
  simp only [h]

/-- The edge moves with the vertex. -/
theorem plane_smul [LocallyPathConnectedSpace W] (g : G) (u : G × ι) :
    letI := vertexAction C hp w₀ deck
    S.plane hp w₀ (g * u.1, u.2) = g • S.plane hp w₀ u := by
  rw [plane, plane, S.piece_smul hp w₀, C.minus_smul, C.plus_smul]
  rfl

variable [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  (hloc : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ (a : X) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))

include hloc

/-- It is an edge of the tree. -/
theorem adj_plane (u : G × ι) :
    (C.graph (p w₀)).Adj (S.plane hp w₀ u).1 (S.plane hp w₀ u).2 := by
  exact C.adj_ends hloc (S.piece hp w₀ u)

/-- An edge has one first side. -/
theorem plane_ne_swap (u v : G × ι) : S.plane hp w₀ u ≠ (S.plane hp w₀ v).swap := fun h =>
  C.minus_ne_plus hloc (S.piece hp w₀ u) (S.piece hp w₀ v)
    ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- The lifted vertices on one surface are joined by lifted edges. -/
theorem reflTransGen_of_plane_eq {u v : G × ι} (h : S.plane hp w₀ u = S.plane hp w₀ v) :
    Relation.ReflTransGen (EdgeRel (liftFaces (smallFaces K) S.shift)) u v :=
  S.reflTransGen u v ((hp.pieceAt_eq_iff w₀ _ _).1
    (C.ends_injective hloc (congrArg Prod.fst h) (congrArg Prod.snd h)))

/-- **Every edge of the tree carries a lifted triangle.** -/
theorem exists_triangle (hK : IsTopologicalManifold 2 K.stdRealization)
    {x y : Canon.Piece (p w₀) C.surfaceᶜ} (h : (C.graph (p w₀)).Adj x y) :
    ∃ t ∈ liftFaces (smallFaces K) S.shift, t.card = 3 ∧
      ∃ a ∈ t, S.plane hp w₀ a = (x, y) ∨ S.plane hp w₀ a = (y, x) := by
  obtain ⟨d, hd⟩ : ∃ d, (C.minus d, C.plus d) = (x, y) ∨ (C.minus d, C.plus d) = (y, x) :=
    ((C.graph_adj_iff hloc).1 h).elim (fun ⟨d, h₁, h₂⟩ => ⟨d, .inl (Prod.ext h₁ h₂)⟩)
      fun ⟨d, h₁, h₂⟩ => ⟨d, .inr (Prod.ext h₁ h₂)⟩
  obtain ⟨w, hw, hwd⟩ := (hp.isPathConnected_pieceSet w₀ d).nonempty
  obtain ⟨⟨g, a⟩, hu⟩ := S.exists_vertex w hw
  have hpiece : S.piece hp w₀ (g, a) = d := ((hp.pieceAt_eq_iff w₀ _ _).2 hu).symm.trans hwd
  obtain ⟨t, ht, hat, h3⟩ := exists_triangle_superset K hK (K.singleton_mem a)
  rw [Finset.singleton_subset_iff] at hat
  have ht' : t ∈ smallFaces K := ⟨ht, .inr h3⟩
  have hedge : ∀ {b c}, b ∈ t → c ∈ t → b ≠ c → ({b, c} : Finset ι) ∈ smallFaces K :=
    fun hb hc hne => isClosedComplex_smallFaces K t ht' h3 _
      (Finset.insert_subset hb (Finset.singleton_subset_iff.2 hc)) (Finset.card_pair hne)
  refine ⟨t.image fun k => (g * S.shift a k, k), ⟨?_, ?_, ?_⟩, ?_, (g, a),
    Finset.mem_image.2 ⟨a, hat, by rw [S.shift_self, mul_one]⟩, by rwa [plane, hpiece]⟩
  · rw [Finset.image_image]
    exact (Finset.image_id' (s := t)).symm ▸ ht'
  · intro u hu v hv e
    simp only [Finset.coe_image, Set.mem_image] at hu hv
    obtain ⟨k, -, rfl⟩ := hu
    obtain ⟨l, -, rfl⟩ := hv
    exact congrArg (fun k => (g * S.shift a k, k)) e
  · intro u hu v hv hne
    simp only [Finset.mem_image] at hu hv
    obtain ⟨k, hk, rfl⟩ := hu
    obtain ⟨l, hl, rfl⟩ := hv
    show g * S.shift a l = g * S.shift a k * S.shift k l
    have hkl : k ≠ l := fun e => hne (e ▸ rfl)
    rw [mul_assoc]
    refine congrArg (g * ·) ?_
    rcases eq_or_ne a k with rfl | hak
    · rw [S.shift_self, one_mul]
    rcases eq_or_ne a l with rfl | hal
    · rw [S.shift_self, S.isCocycle.mul_symm a k hak (hedge hat hk hak)]
    have htri : ({a, k, l} : Finset ι) = t := Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, hat, hk, hl]) (by
        rw [h3, Finset.card_insert_of_notMem (by simp [hak, hal]), Finset.card_pair hkl])
    have h1 := S.isCocycle.triangle a k l hak hkl hal (htri ▸ ht')
    have h2 := S.isCocycle.mul_symm l a hal.symm (hedge hl hat hal.symm)
    exact ((mul_eq_one_iff_eq_inv.1 h1).trans (inv_eq_of_mul_eq_one_right h2)).symm
  · rw [Finset.card_image_of_injective _ fun k l e => congrArg Prod.snd e, h3]

end LiftedSurface

end Manifold3.Pattern
