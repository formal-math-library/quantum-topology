/-
The state sum of Douglas and Reutter as a sum over labellings of simplices.
-/
import Canon.Lemmas.CraneYetter.VecGTrivialBetti
import Canon.Lemmas.DouglasReutter.Locality.Choices
import Canon.Lemmas.Triangulation.OrdSimplex

/-!
# The state sum as a sum over labellings

The labellings of the edges, triangles and tetrahedra of a triangulation that give every simplex
a weight different from zero come from exactly one state in the skeleton together with an index
at every tetrahedron, and their weight is the summand of the state sum.

* `DouglasReutter.Locality.stateSum_eq_complexSum`: the state sum is a sum over labellings.
-/

namespace DouglasReutter.Locality

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex

universe w' w v u u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)]
  {X : Type u₁} [TopologicalSpace X] {T : TriangulationB X} {ρ : Palette M}

/-- A state with values in a palette. -/
structure IsInPalette (Γ : State M T.complex.toPreAbstractSimplicialComplex) (ρ : Palette M) :
    Prop where
  obj : ∀ e, Γ.obj e ∈ ρ.obj
  hom : ∀ t, Γ.hom t ∈ ρ.hom _ _ _

variable {Γ : State M T.complex.toPreAbstractSimplicialComplex}

/-- The state on one tetrahedron. -/
def tetLabelAt (hΓ : IsInPalette Γ ρ)
    (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) : TetLabel ρ :=
  ⟨Γ.obj κ.face3.edge2, Γ.obj κ.face3.edge0, Γ.obj κ.face0.edge0, Γ.obj κ.face3.edge1,
    Γ.obj κ.face0.edge1, Γ.obj κ.face1.edge1, ⟨Γ.hom κ.face3, hΓ.hom κ.face3⟩,
    ⟨Γ.hom κ.face1, hΓ.hom κ.face1⟩, ⟨Γ.hom κ.face0, hΓ.hom κ.face0⟩,
    ⟨Γ.hom κ.face2, hΓ.hom κ.face2⟩⟩

/-- The state on one 4-simplex. -/
def pentLabelAt (hΓ : IsInPalette Γ ρ)
    (ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex) : PentLabel ρ :=
  ⟨Γ.obj ξ.face4.face3.edge2, Γ.obj ξ.face4.face3.edge1, Γ.obj ξ.face4.face2.edge1,
    Γ.obj ξ.face2.face2.edge1, Γ.obj ξ.face4.face3.edge0, Γ.obj ξ.face4.face0.edge1,
    Γ.obj ξ.face0.face2.edge1, Γ.obj ξ.face4.face0.edge0, Γ.obj ξ.face0.face0.edge1,
    Γ.obj ξ.face0.face0.edge0, ⟨Γ.hom ξ.face4.face3, hΓ.hom ξ.face4.face3⟩,
    ⟨Γ.hom ξ.face4.face2, hΓ.hom ξ.face4.face2⟩, ⟨Γ.hom ξ.face2.face2, hΓ.hom ξ.face2.face2⟩,
    ⟨Γ.hom ξ.face4.face1, hΓ.hom ξ.face4.face1⟩, ⟨Γ.hom ξ.face3.face1, hΓ.hom ξ.face3.face1⟩,
    ⟨Γ.hom ξ.face1.face1, hΓ.hom ξ.face1.face1⟩, ⟨Γ.hom ξ.face4.face0, hΓ.hom ξ.face4.face0⟩,
    ⟨Γ.hom ξ.face0.face2, hΓ.hom ξ.face0.face2⟩, ⟨Γ.hom ξ.face0.face1, hΓ.hom ξ.face0.face1⟩,
    ⟨Γ.hom ξ.face0.face0, hΓ.hom ξ.face0.face0⟩⟩

variable [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)

/-- The 10j symbol of a state on basis and dual vectors. -/
theorem pentValue_pentLabelAt (hΓ : IsInPalette Γ ρ) (b : Bool)
    (ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex)
    (c : ∀ κ, Fin (Module.finrank k (Γ.AssocSpace true κ))) :
    pentValue h S b (pentLabelAt hΓ ξ) (c ξ.face0) (c ξ.face1) (c ξ.face2) (c ξ.face3)
        (c ξ.face4) =
      if b then
        Γ.tenJOfSign h S ξ true (Γ.posBasis h ξ.face0 (c ξ.face0))
          (Γ.dualFamily h S _ (Γ.posBasis h ξ.face1) (c ξ.face1))
          (Γ.posBasis h ξ.face2 (c ξ.face2))
          (Γ.dualFamily h S _ (Γ.posBasis h ξ.face3) (c ξ.face3))
          (Γ.posBasis h ξ.face4 (c ξ.face4))
      else
        Γ.tenJOfSign h S ξ false (Γ.dualFamily h S _ (Γ.posBasis h ξ.face0) (c ξ.face0))
          (Γ.posBasis h ξ.face1 (c ξ.face1))
          (Γ.dualFamily h S _ (Γ.posBasis h ξ.face2) (c ξ.face2))
          (Γ.posBasis h ξ.face3 (c ξ.face3))
          (Γ.dualFamily h S _ (Γ.posBasis h ξ.face4) (c ξ.face4)) := by
  cases b <;> rfl

/-- The labels of a state with an index at every tetrahedron. -/
structure IsLabelling (hΓ : IsInPalette Γ ρ)
    (c : ∀ κ, Fin (Module.finrank k (Γ.AssocSpace true κ)))
    (f : Finset (Fin T.numVertices) → Label ρ k) : Prop where
  edge : ∀ e : T.complex.toPreAbstractSimplicialComplex.OrdEdge,
    f {e.1.1, e.1.2} = .inl ⟨Γ.obj e, hΓ.obj e⟩
  tri : ∀ t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
    f {t.1.1, t.1.2.1, t.1.2.2} = .ofTri ⟨Γ.hom t, hΓ.hom t⟩
  tet : ∀ κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
    f {κ.1.1, κ.1.2.1, κ.1.2.2.1, κ.1.2.2.2} = .ofTet (tetLabelAt hΓ κ) (c κ)

omit [IsAlgClosed k] in
/-- The labels determine the state and the indices. -/
theorem IsLabelling.injective {Γ' : State M T.complex.toPreAbstractSimplicialComplex}
    {hΓ : IsInPalette Γ ρ} {hΓ' : IsInPalette Γ' ρ}
    {c : ∀ κ, Fin (Module.finrank k (Γ.AssocSpace true κ))}
    {c' : ∀ κ, Fin (Module.finrank k (Γ'.AssocSpace true κ))}
    {f : Finset (Fin T.numVertices) → Label ρ k} (hf : IsLabelling hΓ c f)
    (hf' : IsLabelling hΓ' c' f) : Γ = Γ' ∧ c ≍ c' := by
  obtain ⟨o, m, hs, hs'⟩ := Γ
  obtain ⟨o', m', hs₂, hs₂'⟩ := Γ'
  obtain rfl : o = o' := funext fun e =>
    congrArg Subtype.val (Sum.inl.inj ((hf.edge e).symm.trans (hf'.edge e)))
  obtain rfl : m = m' := funext fun t => by
    have := (hf.tri t).symm.trans (hf'.tri t)
    simpa using this
  refine ⟨rfl, heq_of_eq (funext fun κ => ?_)⟩
  have := (hf.tet κ).symm.trans (hf'.tet κ)
  simp only [Sum.inr.injEq] at this
  exact sigma_mk_injective
    (β := fun τ : TetLabel ρ => Fin (Module.finrank k (τ.left ⟶ τ.right))) this

omit [IsAlgClosed k] in
/-- Every state with indices has a labelling. -/
theorem exists_isLabelling (hΓ : IsInPalette Γ ρ)
    (c : ∀ κ, Fin (Module.finrank k (Γ.AssocSpace true κ))) (l₀ : Label ρ k) :
    ∃ f, IsLabelling hΓ c f := by
  classical
  refine ⟨fun s => if hs : s ∈ T.complex.faces then
    if h2 : s.card = 2 then
      .inl ⟨_, hΓ.obj (T.ordEdgeEquiv.symm ⟨s, hs, h2⟩)⟩
    else if h3 : s.card = 3 then
      .ofTri ⟨_, hΓ.hom (CraneYetter.ordTriangleEquivSimplex ⟨s, hs, h3⟩)⟩
    else if h4 : s.card = 4 then
      .ofTet (tetLabelAt hΓ (CraneYetter.ordTetrahedronEquiv ⟨s, hs, h4⟩)) (c _)
    else l₀
    else l₀, fun e => ?_, fun t => ?_, fun κ => ?_⟩
  · have h2 : ({e.1.1, e.1.2} : Finset (Fin T.numVertices)).card = 2 := Finset.card_pair e.2.1.ne
    rw [dif_pos e.2.2, dif_pos h2]
    exact congrArg (fun e => (Sum.inl ⟨Γ.obj e, hΓ.obj e⟩ : Label ρ k))
      (T.ordEdgeEquiv.symm_apply_apply e)
  · have h3 : ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin T.numVertices)).card = 3 :=
      (CraneYetter.ordTriangleEquivSimplex.symm t).2.2
    rw [dif_pos t.2.2.2, dif_neg (by omega), dif_pos h3]
    exact congrArg (fun t => (Label.ofTri ⟨Γ.hom t, hΓ.hom t⟩ : Label ρ k))
      (CraneYetter.ordTriangleEquivSimplex.apply_symm_apply t)
  · have hset : (CraneYetter.ordTetrahedronEquiv.symm κ).1 =
        {κ.1.1, κ.1.2.1, κ.1.2.2.1, κ.1.2.2.2} := CraneYetter.image_univ_four _
    have h4 : ({κ.1.1, κ.1.2.1, κ.1.2.2.1, κ.1.2.2.2} : Finset (Fin T.numVertices)).card = 4 :=
      hset ▸ (CraneYetter.ordTetrahedronEquiv.symm κ).2.2
    rw [dif_pos κ.2.2.2.2, dif_neg (by omega), dif_neg (by omega), dif_pos h4]
    refine congrArg (fun κ => (Label.ofTet (tetLabelAt hΓ κ) (c κ) : Label ρ k)) ?_
    rw [← Equiv.eq_symm_apply]
    exact Subtype.ext hset.symm

omit [IsAlgClosed k] in
/-- The vertices of an ordered triangle in increasing order. -/
theorem orderEmbOfFin_triangle (t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle)
    {s : Finset (Fin T.numVertices)} (hs : s = {t.1.1, t.1.2.1, t.1.2.2}) (h3 : s.card = 3) :
    s.orderEmbOfFin h3 0 = t.1.1 ∧ s.orderEmbOfFin h3 1 = t.1.2.1 ∧
      s.orderEmbOfFin h3 2 = t.1.2.2 := by
  subst hs
  have key : ![t.1.1, t.1.2.1, t.1.2.2] = _ := Finset.orderEmbOfFin_unique h3
    (f := ![t.1.1, t.1.2.1, t.1.2.2]) (fun i => by fin_cases i <;> simp)
    (Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i
      exacts [t.2.1, t.2.2.1])
  exact ⟨(congrFun key 0).symm, (congrFun key 1).symm, (congrFun key 2).symm⟩

omit [IsAlgClosed k] in
/-- The faces of an ordered tetrahedron as sets, omitting the vertices in increasing order. -/
theorem erase_tetrahedron (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)
    {s : Finset (Fin T.numVertices)} (hs : s = {κ.1.1, κ.1.2.1, κ.1.2.2.1, κ.1.2.2.2})
    (h4 : s.card = 4) :
    s.erase (s.orderEmbOfFin h4 0) = {κ.face0.1.1, κ.face0.1.2.1, κ.face0.1.2.2} ∧
      s.erase (s.orderEmbOfFin h4 1) = {κ.face1.1.1, κ.face1.1.2.1, κ.face1.1.2.2} ∧
      s.erase (s.orderEmbOfFin h4 2) = {κ.face2.1.1, κ.face2.1.2.1, κ.face2.1.2.2} ∧
      s.erase (s.orderEmbOfFin h4 3) = {κ.face3.1.1, κ.face3.1.2.1, κ.face3.1.2.2} := by
  subst hs
  have key := Finset.orderEmbOfFin_unique h4 (f := CraneYetter.tetFun κ)
    (fun i => by fin_cases i <;> simp [CraneYetter.tetFun]) (CraneYetter.strictMono_tetFun κ)
  rw [← congrFun key 0, ← congrFun key 1, ← congrFun key 2, ← congrFun key 3]
  obtain ⟨⟨a, b, c, d⟩, hab, hbc, hcd, hm⟩ := κ
  simp only [CraneYetter.tetFun, OrdTetrahedron.face0, OrdTetrahedron.face1, OrdTetrahedron.face2,
    OrdTetrahedron.face3]
  have := hab.ne; have := hbc.ne; have := hcd.ne; have := (hab.trans hbc).ne
  have := (hbc.trans hcd).ne; have := (hab.trans (hbc.trans hcd)).ne
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;> simp <;> grind

omit [IsAlgClosed k] in
/-- The faces of an ordered 4-simplex as sets, omitting the vertices in increasing order. -/
theorem erase_fourSimplex (ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex)
    {s : Finset (Fin T.numVertices)}
    (hs : s = {ξ.1.1, ξ.1.2.1, ξ.1.2.2.1, ξ.1.2.2.2.1, ξ.1.2.2.2.2}) (h5 : s.card = 5) :
    (fun i => s.erase (s.orderEmbOfFin h5 i)) = fun i =>
      ![({ξ.face0.1.1, ξ.face0.1.2.1, ξ.face0.1.2.2.1, ξ.face0.1.2.2.2} : Finset _),
        {ξ.face1.1.1, ξ.face1.1.2.1, ξ.face1.1.2.2.1, ξ.face1.1.2.2.2},
        {ξ.face2.1.1, ξ.face2.1.2.1, ξ.face2.1.2.2.1, ξ.face2.1.2.2.2},
        {ξ.face3.1.1, ξ.face3.1.2.1, ξ.face3.1.2.2.1, ξ.face3.1.2.2.2},
        {ξ.face4.1.1, ξ.face4.1.2.1, ξ.face4.1.2.2.1, ξ.face4.1.2.2.2}] i := by
  subst hs
  have key := Finset.orderEmbOfFin_unique h5 (f := ξ.toFun)
    (fun i => by fin_cases i <;> simp [OrdFourSimplex.toFun]) (CraneYetter.strictMono_toFun ξ)
  funext i
  rw [← congrFun key i]
  obtain ⟨⟨a, b, c, d, e⟩, hab, hbc, hcd, hde, hm⟩ := ξ
  simp only [OrdFourSimplex.toFun, OrdFourSimplex.face0, OrdFourSimplex.face1,
    OrdFourSimplex.face2, OrdFourSimplex.face3, OrdFourSimplex.face4]
  have := hab.ne; have := hbc.ne; have := hcd.ne; have := hde.ne; have := (hab.trans hbc).ne
  have := (hbc.trans hcd).ne; have := (hcd.trans hde).ne
  have := (hab.trans (hbc.trans hcd)).ne; have := (hbc.trans (hcd.trans hde)).ne
  have := (hab.trans (hbc.trans (hcd.trans hde))).ne
  fin_cases i <;> ext x <;> simp <;> grind

omit [IsAlgClosed k] in
/-- Only the labels of faces with two to four vertices matter. -/
theorem IsLabelling.congr {hΓ : IsInPalette Γ ρ}
    {c : ∀ κ, Fin (Module.finrank k (Γ.AssocSpace true κ))}
    {f g : Finset (Fin T.numVertices) → Label ρ k} (hf : IsLabelling hΓ c f)
    (hfg : ∀ s ∈ T.complex.faces, 2 ≤ s.card → s.card ≤ 4 → g s = f s) : IsLabelling hΓ c g := by
  refine ⟨fun e => ?_, fun t => ?_, fun κ => ?_⟩
  · have := Finset.card_pair e.2.1.ne
    rw [hfg _ e.2.2 this.ge (by omega)]
    exact hf.edge e
  · have := (CraneYetter.ordTriangleEquivSimplex.symm t).2.2
    rw [hfg _ t.2.2.2 (this.symm ▸ by norm_num : 2 ≤ _) (this.symm ▸ by norm_num : _ ≤ 4)]
    exact hf.tri t
  · have := (CraneYetter.ordTetrahedronEquiv.symm κ).2.2
    rw [show (CraneYetter.ordTetrahedronEquiv.symm κ).1 = _ from
      CraneYetter.image_univ_four _] at this
    rw [hfg _ κ.2.2.2.2 (this.symm ▸ by norm_num : 2 ≤ _) (this.symm ▸ le_rfl : _ ≤ 4)]
    exact hf.tet κ

omit [IsAlgClosed k] in
/-- A state with indices fixes the labels of the faces with two to four vertices. -/
theorem IsLabelling.eq_of_mem {hΓ : IsInPalette Γ ρ}
    {c : ∀ κ, Fin (Module.finrank k (Γ.AssocSpace true κ))}
    {f f' : Finset (Fin T.numVertices) → Label ρ k} (hf : IsLabelling hΓ c f)
    (hf' : IsLabelling hΓ c f') {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces)
    (h2 : 2 ≤ s.card) (h4 : s.card ≤ 4) : f s = f' s := by
  obtain h2 | h3 | h4 : s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
  · have he := T.ordEdgeEquiv.apply_symm_apply ⟨s, hs, h2⟩
    rw [← show ({_, _} : Finset _) = s from congrArg Subtype.val he, hf.edge, hf'.edge]
  · have he := CraneYetter.ordTriangleEquivSimplex.symm_apply_apply ⟨s, hs, h3⟩
    rw [← show ({_, _, _} : Finset _) = s from congrArg Subtype.val he, hf.tri, hf'.tri]
  · let κ := CraneYetter.ordTetrahedronEquiv ⟨s, hs, h4⟩
    have he := CraneYetter.ordTetrahedronEquiv.symm_apply_apply ⟨s, hs, h4⟩
    have hset : s = {κ.1.1, κ.1.2.1, κ.1.2.2.1, κ.1.2.2.2} :=
      (congrArg Subtype.val he).symm.trans (CraneYetter.image_univ_four _)
    exact (congrArg f hset).trans
      ((hf.tet κ).trans ((hf'.tet κ).symm.trans (congrArg f' hset.symm)))

variable {oT : T.Orientation 4} {σ : Finset (Fin T.numVertices) → ℤˣ}
  {D : Finset (Finset (Fin T.numVertices))}
  [Fintype T.complex.toPreAbstractSimplicialComplex.OrdEdge]
  [Fintype T.complex.toPreAbstractSimplicialComplex.OrdTriangle]
  [Fintype T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex]

open scoped Classical in
/-- The weight of the labels of a state with indices is the summand of the state sum. -/
theorem prod_weight_of_isLabelling (hσ : ∀ s : T.Simplex 4, σ s.1 = oT.sign s)
    (hD : ∀ s, s ∈ D ↔ s ∈ T.complex.faces) {hΓ : IsInPalette Γ ρ}
    {c : ∀ κ, Fin (Module.finrank k (Γ.AssocSpace true κ))}
    {f : Finset (Fin T.numVertices) → Label ρ k} (hf : IsLabelling hΓ c f) :
    ∏ s ∈ D, weight h S (full ρ _) σ f s =
      ((Bicategory.dim B k)⁻¹) ^ T.numVertices *
        (∏ᶠ a : T.complex.toPreAbstractSimplicialComplex.OrdEdge,
          (h.simpleDim S ⟨Γ.obj a, Γ.isSimple_obj a⟩)⁻¹) *
        (∏ᶠ t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle, h.dim S (Γ.hom t)) *
        ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
          if ∃ s : T.Simplex 4, (∀ j, s.vertex j = ξ.toFun j) ∧ oT.sign s = 1 then
            Γ.tenJOfSign h S ξ true (Γ.posBasis h ξ.face0 (c ξ.face0))
              (Γ.dualFamily h S _ (Γ.posBasis h ξ.face1) (c ξ.face1))
              (Γ.posBasis h ξ.face2 (c ξ.face2))
              (Γ.dualFamily h S _ (Γ.posBasis h ξ.face3) (c ξ.face3))
              (Γ.posBasis h ξ.face4 (c ξ.face4))
          else
            Γ.tenJOfSign h S ξ false
              (Γ.dualFamily h S _ (Γ.posBasis h ξ.face0) (c ξ.face0))
              (Γ.posBasis h ξ.face1 (c ξ.face1))
              (Γ.dualFamily h S _ (Γ.posBasis h ξ.face2) (c ξ.face2))
              (Γ.posBasis h ξ.face3 (c ξ.face3))
              (Γ.dualFamily h S _ (Γ.posBasis h ξ.face4) (c ξ.face4)) := by
  let w := weight h S (full ρ _) σ f
  have hsub : ∀ (d : ℕ) (G : T.Simplex d → k), (∀ s : T.Simplex d, w s.1 = G s) →
      ∏ s ∈ D.filter (fun s => s.card = d + 1), w s = ∏ s : T.Simplex d, G s := fun d G hG => by
    rw [Finset.prod_subtype _ (p := fun s => s ∈ T.complex.faces ∧ s.card = d + 1)
      (fun s => by rw [Finset.mem_filter, hD])]
    exact Finset.prod_congr rfl fun s _ => hG s
  have hsplit : ∏ s ∈ D, w s = (∏ s ∈ D.filter (fun s => s.card = 0 + 1), w s) *
      (∏ s ∈ D.filter (fun s => s.card = 1 + 1), w s) *
      (∏ s ∈ D.filter (fun s => s.card = 2 + 1), w s) *
      ∏ s ∈ D.filter (fun s => s.card = 4 + 1), w s := by
    rw [Finset.prod_filter, Finset.prod_filter, Finset.prod_filter, Finset.prod_filter,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s hs => ?_
    by_cases h4 : s.card = 4
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), one_mul,
        one_mul, one_mul]
      obtain ⟨κ, hκ⟩ := CraneYetter.ordTetrahedronEquiv.symm.surjective
        (⟨s, (hD s).1 hs, h4⟩ : T.Simplex 3)
      have hset : s = {κ.1.1, κ.1.2.1, κ.1.2.2.1, κ.1.2.2.2} :=
        (congrArg Subtype.val hκ).symm.trans (CraneYetter.image_univ_four _)
      obtain ⟨e0, e1, e2, e3⟩ := erase_tetrahedron κ hset h4
      simp only [w, weight, if_neg (show ¬s.card = 1 by omega),
        if_neg (show ¬s.card = 2 by omega), dif_neg (show ¬s.card = 3 by omega), dif_pos h4,
        e0, e1, e2, e3, hf.tri]
      rw [hset, hf.tet κ]
      exact if_pos ⟨rfl, rfl, rfl, rfl⟩
    · have hpos : 0 < s.card :=
        Finset.card_pos.2 (T.complex.isRelLowerSet_faces ((hD s).1 hs)).1
      by_cases h1 : s.card = 1; · simp [h1]
      by_cases h2 : s.card = 2; · simp [h2]
      by_cases h3 : s.card = 3; · simp [h3]
      by_cases h5 : s.card = 5; · simp [h5]
      simp [w, weight, h1, h2, h3, h4, h5]
  refine hsplit.trans (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_)
  · rw [hsub 0 (fun _ => (Bicategory.dim B k)⁻¹) fun s => by
      simp only [w, weight, s.2.2, if_pos, vertexWeight], Finset.prod_const, Finset.card_univ]
    congr 1
    refine Eq.trans (Fintype.card_congr ?_) (Fintype.card_fin _)
    exact (Equiv.ofBijective (fun v => (⟨{v}, T.complex.singleton_mem v,
      Finset.card_singleton v⟩ : T.Simplex 0))
      ⟨fun a b hab => Finset.singleton_injective (congrArg Subtype.val hab), fun s => by
        obtain ⟨v, hv⟩ := Finset.card_eq_one.1 s.2.2
        exact ⟨v, Subtype.ext hv.symm⟩⟩).symm
  · rw [hsub 1 (fun s => (h.simpleDim S
      ⟨_, Γ.isSimple_obj (T.ordEdgeEquiv.symm s)⟩)⁻¹), finprod_eq_prod_of_fintype]
    · exact Fintype.prod_equiv T.ordEdgeEquiv.symm _ _ fun _ => rfl
    · intro s
      have he := hf.edge (T.ordEdgeEquiv.symm s)
      rw [show ({(T.ordEdgeEquiv.symm s).1.1, (T.ordEdgeEquiv.symm s).1.2} : Finset _) = s.1
        from s.pair_vertex] at he
      simp only [w, weight, if_neg (show ¬s.1.card = 1 by rw [s.2.2]; omega),
        if_pos (show s.1.card = 2 from s.2.2), he, edgeWeight]
      exact if_pos (hΓ.obj _)
  · rw [hsub 2 (fun s => h.dim S (Γ.hom (CraneYetter.ordTriangleEquivSimplex s))),
      finprod_eq_prod_of_fintype]
    · exact Fintype.prod_equiv CraneYetter.ordTriangleEquivSimplex _ _ fun _ => rfl
    · intro s
      set t := CraneYetter.ordTriangleEquivSimplex s with ht
      have hset : s.1 = {t.1.1, t.1.2.1, t.1.2.2} := congrArg Subtype.val
        ((Equiv.eq_symm_apply _).2 ht.symm)
      obtain ⟨v0, v1, v2⟩ := orderEmbOfFin_triangle t hset s.2.2
      have e01 := hf.edge t.edge2
      have e12 := hf.edge t.edge0
      have e02 := hf.edge t.edge1
      simp only [OrdTriangle.edge0, OrdTriangle.edge1, OrdTriangle.edge2] at e01 e12 e02
      simp only [w, weight, if_neg (show ¬s.1.card = 1 by rw [s.2.2]; omega),
        if_neg (show ¬s.1.card = 2 by rw [s.2.2]; omega),
        dif_pos (show s.1.card = 3 from s.2.2), v0, v1, v2, e01, e12, e02]
      rw [show f s.1 = _ from (congrArg f hset).trans (hf.tri t)]
      exact if_pos ⟨rfl, rfl, rfl, hΓ.hom t⟩
  · rw [hsub 4 (fun s => pentValue h S (decide (oT.sign s = 1))
      (pentLabelAt hΓ (CraneYetter.ordFourSimplexEquiv s))
      (c (CraneYetter.ordFourSimplexEquiv s).face0) (c (CraneYetter.ordFourSimplexEquiv s).face1)
      (c (CraneYetter.ordFourSimplexEquiv s).face2) (c (CraneYetter.ordFourSimplexEquiv s).face3)
      (c (CraneYetter.ordFourSimplexEquiv s).face4)), finprod_eq_prod_of_fintype]
    · refine Fintype.prod_equiv CraneYetter.ordFourSimplexEquiv _ _ fun s => ?_
      refine (pentValue_pentLabelAt h S hΓ _ (CraneYetter.ordFourSimplexEquiv s) c).trans
        (if_congr ?_ rfl rfl)
      rw [decide_eq_true_iff]
      exact (CraneYetter.ordFourSimplexEquiv_mem_iff oT
        {ξ | ∃ s : T.Simplex 4, (∀ j, s.vertex j = ξ.toFun j) ∧ oT.sign s = 1}
        (fun _ => Iff.rfl) s).symm
    · intro s
      set ξ := CraneYetter.ordFourSimplexEquiv s with hξ
      have hset : s.1 = {ξ.1.1, ξ.1.2.1, ξ.1.2.2.1, ξ.1.2.2.2.1, ξ.1.2.2.2.2} :=
        (congrArg Subtype.val ((Equiv.eq_symm_apply _).2 hξ.symm)).trans
          (CraneYetter.image_univ_five _)
      have herase := erase_fourSimplex ξ hset s.2.2
      have hc : s.1.card = 5 := s.2.2
      simp only [w, weight, if_neg (show ¬s.1.card = 1 by omega),
        if_neg (show ¬s.1.card = 2 by omega), dif_neg (show ¬s.1.card = 3 by omega),
        dif_neg (show ¬s.1.card = 4 by omega), dif_pos hc, hσ]
      refine pentWeight_eq h S _ _ _ _ _ _ _ (funext fun j => ?_)
      rw [show f (s.1.erase (s.1.orderEmbOfFin hc j)) = _ from congrArg f (congrFun herase j)]
      fin_cases j <;> exact hf.tet _

omit [Fintype T.complex.toPreAbstractSimplicialComplex.OrdEdge]
  [Fintype T.complex.toPreAbstractSimplicialComplex.OrdTriangle]
  [Fintype T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex] in
/-- Labels of weight different from zero come from a state with indices. -/
theorem exists_isLabelling_of_prod_ne_zero (hD : ∀ s, s ∈ D ↔ s ∈ T.complex.faces)
    {f : Finset (Fin T.numVertices) → Label ρ k}
    (hf : ∏ s ∈ D, weight h S (full ρ _) σ f s ≠ 0) :
    ∃ (Γ : State M T.complex.toPreAbstractSimplicialComplex) (hΓ : IsInPalette Γ ρ)
      (c : ∀ κ, Fin (Module.finrank k (Γ.AssocSpace true κ))), IsLabelling hΓ c f := by
  classical
  have hw : ∀ s, s ∈ T.complex.faces → weight h S (full ρ _) σ (f) s ≠ 0 := fun s hs h0 =>
    hf (Finset.prod_eq_zero ((hD s).2 hs) h0)
  have hedge : ∀ e : T.complex.toPreAbstractSimplicialComplex.OrdEdge,
      ∃ a : ρ.obj, f {e.1.1, e.1.2} = .inl a := fun e => by
    have := hw _ e.2.2
    have hc := Finset.card_pair e.2.1.ne
    rw [weight, if_neg (by omega), if_pos hc] at this
    rcases hl : f {e.1.1, e.1.2} with a | _ | _
    · exact ⟨a, rfl⟩
    all_goals exact absurd (by rw [hl]; rfl) this
  choose o ho using hedge
  have htri : ∀ t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      ∃ m : ρ.hom (o t.edge2).1 (o t.edge0).1 (o t.edge1).1,
        f {t.1.1, t.1.2.1, t.1.2.2} = .ofTri m := fun t => by
    have := hw _ t.2.2.2
    have hc : ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin T.numVertices)).card = 3 :=
      (CraneYetter.ordTriangleEquivSimplex.symm t).2.2
    obtain ⟨v0, v1, v2⟩ := orderEmbOfFin_triangle t rfl hc
    have e01 := ho t.edge2
    have e12 := ho t.edge0
    have e02 := ho t.edge1
    simp only [OrdTriangle.edge0, OrdTriangle.edge1, OrdTriangle.edge2] at e01 e12 e02
    rw [weight, if_neg (by omega), if_neg (by omega), dif_pos hc] at this
    simp only [v0, v1, v2, e01, e12, e02] at this
    rcases hl : f {t.1.1, t.1.2.1, t.1.2.2} with _ | ⟨A, Y, Z, m⟩ | _
    · exact absurd (by rw [hl]; rfl) this
    · rw [hl] at this
      simp only [triWeight, IsObj] at this
      obtain ⟨hA, hY, hZ, -⟩ := (ite_ne_right_iff.1 this).1
      subst hA hY hZ
      exact ⟨m, rfl⟩
    · exact absurd (by rw [hl]; rfl) this
  choose m hm using htri
  let Γ : State M T.complex.toPreAbstractSimplicialComplex :=
    ⟨fun e => (o e).1, fun t => (m t).1, fun e => ρ.isSimple_of_mem (o e).2,
      fun t => ρ.simple_of_mem (m t).2⟩
  have hΓ : IsInPalette Γ ρ := ⟨fun e => (o e).2, fun t => (m t).2⟩
  have htet : ∀ κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
      ∃ c : Fin (Module.finrank k (Γ.AssocSpace true κ)),
        f {κ.1.1, κ.1.2.1, κ.1.2.2.1, κ.1.2.2.2} = .ofTet (tetLabelAt hΓ κ) c := fun κ => by
    have := hw _ κ.2.2.2.2
    have hc : ({κ.1.1, κ.1.2.1, κ.1.2.2.1, κ.1.2.2.2} : Finset (Fin T.numVertices)).card = 4 :=
      (congrArg Finset.card (CraneYetter.image_univ_four _).symm).trans
        (CraneYetter.ordTetrahedronEquiv.symm κ).2.2
    obtain ⟨e0, e1, e2, e3⟩ := erase_tetrahedron κ rfl hc
    rw [weight, if_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_pos hc] at this
    simp only [e0, e1, e2, e3, hm] at this
    rcases hl : f {κ.1.1, κ.1.2.1, κ.1.2.2.1, κ.1.2.2.2} with _ | _ | ⟨τ, c⟩
    · exact absurd (by rw [hl]; rfl) this
    · exact absurd (by rw [hl]; rfl) this
    · rw [hl] at this
      simp only [tetWeight] at this
      obtain ⟨ha, hb, hc', hd⟩ := (ite_ne_right_iff.1 this).1
      obtain ⟨a, b, c', d, e, z, t1, t2, t3, t4⟩ := τ
      cases ha; cases hb; cases hc'; cases hd
      exact ⟨c, rfl⟩
  choose c hc using htet
  exact ⟨Γ, hΓ, c, ho, hm, hc⟩

omit [Fintype T.complex.toPreAbstractSimplicialComplex.OrdEdge]
  [Fintype T.complex.toPreAbstractSimplicialComplex.OrdTriangle]
  [Fintype T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex] in

open scoped Classical in
/-- **The state sum is the sum over the labellings of the faces.** -/
theorem stateSum_eq_complexSum [CharZero k] (hS : S.IsSpherical)
    (hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2) (Ω : Skeleton M)
    (oT : T.Orientation 4) {σ : Finset (Fin T.numVertices) → ℤˣ}
    (hσ : ∀ s : T.Simplex 4, σ s.1 = oT.sign s) {D : Finset (Finset (Fin T.numVertices))}
    (hD : ∀ s, s ∈ D ↔ s ∈ T.complex.faces)
    (f₀ : Finset (Fin T.numVertices) → Label (ofSkeleton h Ω) k) :
    stateSum h S hS hT Ω oT = complexSum h S (full (ofSkeleton h Ω) _) σ D f₀ := by
  let ρ := ofSkeleton h Ω
  let I := Σ Γ : {Γ : State M T.complex.toPreAbstractSimplicialComplex // Γ.IsIn Ω},
    ∀ κ, Fin (Module.finrank k (Γ.1.AssocSpace true κ))
  have hin : ∀ i : I, IsInPalette i.1.1 ρ := fun i => ⟨i.1.2.1, i.1.2.2⟩
  have := finite_label (ω := ρ) (k := k)
  have := finite_isIn h (K := T.complex.toPreAbstractSimplicialComplex) Ω
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron :=
    Finite.of_equiv _ CraneYetter.ordTetrahedronEquiv
  have := Fintype.ofEquiv (T.Simplex 1) T.ordEdgeEquiv.symm
  have := Fintype.ofEquiv (T.Simplex 2) (CraneYetter.ordTriangleEquivSimplex (T := T))
  have := Fintype.ofEquiv (T.Simplex 4) (CraneYetter.ordFourSimplexEquiv (T := T))
  have := Fintype.ofFinite {Γ : State M T.complex.toPreAbstractSimplicialComplex // Γ.IsIn Ω}
  have := fun Γ : {Γ : State M T.complex.toPreAbstractSimplicialComplex // Γ.IsIn Ω} =>
    Fintype.ofFinite (∀ κ, Fin (Module.finrank k (Γ.1.AssocSpace true κ)))
  choose F hF using fun i : I => exists_isLabelling (hin i) i.2 (f₀ ∅)
  let ext (g : labelled D → Label ρ k) (s : Finset (Fin T.numVertices)) : Label ρ k :=
    if hs : s ∈ labelled D then g ⟨s, hs⟩ else f₀ s
  have hext : ∀ i : I, IsLabelling (hin i) i.2 (ext fun s => F i s.1) := fun i =>
    (hF i).congr fun s hs h2 h4 => dif_pos (Finset.mem_filter.2 ⟨(hD s).2 hs, h2, h4⟩)
  -- labellings without a state have weight zero
  have hzero : ∀ g : labelled D → Label ρ k,
      (∏ s ∈ D, weight h S (full ρ _) σ (ext g) s) ≠ 0 →
        g ∈ Set.range (fun (i : I) (s : labelled D) => F i s.1) := by
    intro g hg
    obtain ⟨Γ, hΓ, c, hg'⟩ := exists_isLabelling_of_prod_ne_zero h S hD hg
    refine ⟨⟨⟨Γ, hΓ.obj, hΓ.hom⟩, c⟩, funext fun ⟨s, hs⟩ => ?_⟩
    obtain ⟨hsD, h2, h4⟩ := Finset.mem_filter.1 hs
    exact ((hF _).eq_of_mem hg' ((hD s).1 hsD) h2 h4).trans (dif_pos hs)
  -- the two sums
  have hinj : Function.Injective fun (i : I) (s : labelled D) => F i s.1 := fun i j hij => by
    obtain ⟨h₁, h₂⟩ := (hext i).injective (hΓ' := hin j)
      (by rw [show (fun s : labelled D => F i s.1) = fun s => F j s.1 from hij]; exact hext j)
    exact Sigma.ext (Subtype.ext h₁) h₂
  have := Fintype.ofFinite (labelled D → Label ρ k)
  change stateSumWith h S Ω oT _ _ = ∑ᶠ g : labelled D → Label ρ k,
    ∏ s ∈ D, weight h S (full ρ _) σ (ext g) s
  rw [stateSumWith, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp only [State.action_eq_finsum_ite, finsum_eq_sum_of_fintype, Finset.mul_sum]
  calc _ = ∑ Γ, ∑ c, ∏ s ∈ D, weight h S (full ρ _) σ (ext fun s => F ⟨Γ, c⟩ s.1) s :=
        Finset.sum_congr rfl fun Γ _ => Finset.sum_congr rfl fun c _ =>
          (prod_weight_of_isLabelling h S hσ hD (hext ⟨Γ, c⟩)).symm
    _ = ∑ i : I, ∏ s ∈ D, weight h S (full ρ _) σ (ext fun s => F i s.1) s :=
        (Fintype.sum_sigma fun i : I =>
          ∏ s ∈ D, weight h S (full ρ _) σ (ext fun s => F i s.1) s).symm
    _ = _ := Fintype.sum_of_injective _ hinj _ _
      (fun g hg => not_ne_iff.1 fun hne => hg (hzero g hne)) fun _ => rfl

end DouglasReutter.Locality
