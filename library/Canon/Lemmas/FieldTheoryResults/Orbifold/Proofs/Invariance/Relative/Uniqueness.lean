/-
Topological triangulations of a bordism with the given ends have the invariant value.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.Transport
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.BordismInvariance
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Relative.BordismMap
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Relative.ConeableLinks
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Relative.EndVertices
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Relative.PairTransport

/-!
# Uniqueness of invariant values among topological triangulations

A quantity of triangulations with signs and no degrees that is invariant under changes takes on a
triangulation of a bordism of any class, with full ends, the value it takes on the triangulations
of class `C¹` with the same ordered ends: a piecewise linear homeomorphism, the identity on the
boundary and homotopic to the identity of pairs, gives a chain of changes carrying the signs.

## Main results

* `FieldTheoryResults.Orbifold.eq_of_endsVertex`: two triangulations with one boundary, one of class `C¹`.
* `FieldTheoryResults.Orbifold.eq_of_isChangeInvariant_topological`: the value on the bordism.
-/

open Set Function Manifold AbstractSimplicialComplex TriangulationB DefectTQFT DefectTQFT.Away
open Canon.Stellar (baseFaces push)
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The triangulations of an empty space are all equal. -/
theorem eq_of_isEmpty {Z : Type*} [TopologicalSpace Z] [IsEmpty Z] (T T' : TriangulationB Z) :
    T = T' := by
  have h0 : ∀ R : TriangulationB Z, R.numVertices = 0 := fun R => by
    by_contra hne
    obtain ⟨y, -, -⟩ := TriangulationB.exists_barycentre (T := R)
      (R.singleton_mem ⟨0, Nat.pos_of_ne_zero hne⟩)
    exact isEmptyElim (R.toHomeomorph y)
  obtain ⟨n, F, hF, hFd, hF₁, e⟩ := T
  obtain ⟨n', F', hF', hFd', hF₁', e'⟩ := T'
  obtain rfl : n = 0 := h0 ⟨n, F, hF, hFd, hF₁, e⟩
  obtain rfl : n' = 0 := h0 ⟨n', F', hF', hFd', hF₁', e'⟩
  obtain rfl : F = F' := Set.ext fun s => iff_of_false
    (fun hs => by obtain ⟨i, -⟩ := hF s hs; exact i.elim0)
    fun hs => by obtain ⟨i, -⟩ := hF' s hs; exact i.elim0
  obtain rfl : e = e' := Homeomorph.ext fun y => isEmptyElim (e y)
  rfl

/-- Names of the vertices of a second complex that agree with the numbers of the first on common
vertices and are larger on the others. -/
theorem exists_names {n N N' : ℕ} {ι : Fin n → Fin N} {κ : Fin n → Fin N'} (hι : Injective ι)
    (hκ : Injective κ) :
    ∃ θ : Fin N' ↪ ℕ, (∀ u, θ (κ u) = ι u) ∧ ∀ a, θ a < N → a ∈ range κ := by
  let g : Fin N' → ℕ := Function.extend κ (fun u => (ι u : ℕ)) fun w => N + w
  have hext : ∀ u, g (κ u) = ι u := fun u => hκ.extend_apply _ _ u
  have hnot : ∀ a, a ∉ range κ → g a = N + a := fun a ha => Function.extend_apply' _ _ _ ha
  refine ⟨⟨g, fun a b e => ?_⟩, hext, fun a ha => by_contra fun h => ?_⟩
  · by_cases ha : a ∈ range κ <;> by_cases hb : b ∈ range κ
    · obtain ⟨u, rfl⟩ := ha
      obtain ⟨w, rfl⟩ := hb
      rw [hext, hext] at e
      exact congrArg _ (hι (Fin.ext e))
    · obtain ⟨u, rfl⟩ := ha
      rw [hext, hnot _ hb] at e
      omega
    · obtain ⟨w, rfl⟩ := hb
      rw [hnot _ ha, hext] at e
      omega
    · rw [hnot _ ha, hnot _ hb] at e
      exact Fin.ext (by omega)
  · change g a < N at ha
    rw [hnot a h] at ha
    omega

/-- The support of an extension by zero. -/
theorem filter_extend_ne_zero {n N : ℕ} {j : Fin n → Fin N} (hj : Injective j) (y : Fin n → ℝ) :
    Finset.univ.filter (Function.extend j y 0 · ≠ 0) =
      (Finset.univ.filter (y · ≠ 0)).image j := by
  ext v
  by_cases hv : ∃ u, j u = v
  · obtain ⟨u, rfl⟩ := hv
    simp [hj.extend_apply, hj.eq_iff]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Function.extend_apply' _ _ _ hv]
    exact iff_of_false (fun h => h rfl) fun ⟨w, _, e⟩ => hv ⟨w, e⟩

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {α : Sort*}
  {v : ∀ T : TriangulationB W.carrier, (T.Simplex 3 → ℤˣ) →
    (Fin T.numVertices → Fin T.numVertices → PUnit.{1}) → α}
  (hv : IsChangeInvariant (d := 2) W.orientation v)

include hv in
open Classical in
/-- **Triangulations with one boundary have one value**, the first of class `C¹`. -/
theorem eq_of_endsVertex [Nonempty W.carrier] {Q : TriangulationB (X.carrier ⊕ Y.carrier)}
    (hQ : Q.IsOfClass (𝓡 2) 1) {S T : TriangulationB W.carrier}
    (hS : S.IsOfClass (𝓡∂ (2 + 1)) 1) {ι : Fin Q.numVertices → Fin S.numVertices}
    {κ : Fin Q.numVertices → Fin T.numVertices} (hι : Injective ι) (hκ : Injective κ)
    (hfull : ∀ s, s.image ι ∈ S.faces ↔ s ∈ Q.faces)
    (hfull' : ∀ s, s.image κ ∈ T.faces ↔ s ∈ Q.faces)
    (happly : ∀ (y : Q.complex.stdRealization) (z : S.complex.stdRealization),
      (∀ v, (z : Fin S.numVertices → ℝ) (ι v) = (y : Fin Q.numVertices → ℝ) v) →
        S.toHomeomorph z =
          Manifold.elimCollar W.inCollar W.outCollar (halfLineMk 0, Q.toHomeomorph y))
    (happly' : ∀ (y : Q.complex.stdRealization) (z : T.complex.stdRealization),
      (∀ v, (z : Fin T.numVertices → ℝ) (κ v) = (y : Fin Q.numVertices → ℝ) v) →
        T.toHomeomorph z =
          Manifold.elimCollar W.inCollar W.outCollar (halfLineMk 0, Q.toHomeomorph y))
    (hlt : ∀ u w, {u, w} ∈ Q.faces → ι u < ι w → κ u < κ w)
    {ε : S.Simplex 3 → ℤˣ} (hε : IsFundamentalCycle W.orientation (S.signedChain ε))
    {ε' : T.Simplex 3 → ℤˣ} (hε' : IsFundamentalCycle W.orientation (T.signedChain ε'))
    (h : Fin S.numVertices → Fin S.numVertices → PUnit.{1})
    (h' : Fin T.numVertices → Fin T.numVertices → PUnit.{1}) :
    v T ε' h' = v S ε h := by
  obtain ⟨D⟩ := exists_boundaryMatch hι hκ hfull hfull' happly happly'
  obtain ⟨g, cc, hcc, hfix, hH⟩ := exists_plHomeomorph_of_ends D
  obtain ⟨θ', hθ', hθ'lt⟩ := exists_names (N := S.numVertices) hι hκ
  let θ : Fin S.numVertices ↪ ℕ := Fin.valEmbedding
  set P : Finset ℕ := Finset.univ.image (θ ∘ ι)
  have hP : ∀ a, θ' a ∈ P ↔ a ∈ range κ := fun a => by
    refine ⟨fun h => hθ'lt a ?_, ?_⟩
    · obtain ⟨u, -, hu⟩ := Finset.mem_image.1 h
      exact hu ▸ (ι u).isLt
    · rintro ⟨u, rfl⟩
      exact (hθ' u).symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ u)
  have hPS : (Finset.univ.image ι).image θ = P := Finset.image_image
  have hPT : (Finset.univ.image κ).image θ' = P :=
    Finset.image_image.trans (Finset.image_congr fun u _ => hθ' u)
  have hmemι : ∀ i, θ i ∈ P → i ∈ range ι := fun i hi =>
    let ⟨u, _, hu⟩ := Finset.mem_image.1 hi; ⟨u, θ.injective hu⟩
  -- the homeomorphism is the identity on the boundary
  have hext : ∀ {R : TriangulationB W.carrier} {j : Fin Q.numVertices → Fin R.numVertices},
      Injective j → (∀ s, s.image j ∈ R.faces ↔ s ∈ Q.faces) → ∀ w ∈ Q.complex.stdRealization,
      Function.extend j w 0 ∈ R.complex.stdRealization := fun {R j} hj hf w hw => by
    obtain ⟨s, hs, hws⟩ := mem_iUnion₂.1 hw
    exact mem_iUnion₂.2 ⟨_, (hf s).2 hs, TriangulationB.extend_mem_closedFace hj hws⟩
  have hgid : ∀ w ∈ Q.complex.stdRealization,
      g.toFun (Function.extend ι w 0) = Function.extend κ w 0 := fun w hw => by
    let z : S.complex.stdRealization := ⟨_, hext hι hfull w hw⟩
    let z' : T.complex.stdRealization := ⟨_, hext hκ hfull' w hw⟩
    have hz := happly ⟨w, hw⟩ z fun u => hι.extend_apply _ _ u
    have hb : S.toHomeomorph z ∈ (𝓡∂ (2 + 1)).boundary W.carrier := by
      rw [hz, boundary_eq_endsCollar W]
      exact ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
    have e : cc z = z' := T.toHomeomorph.injective ((hfix z hb).trans
      (hz.trans (happly' ⟨w, hw⟩ z' fun u => hκ.extend_apply _ _ u).symm))
    exact (hcc z).symm.trans (congrArg Subtype.val e)
  have hagree : ∀ x ∈ Canon.geometricRealization S.complex,
      (Finset.univ.filter (x · ≠ 0)).image θ ⊆ P ∨
          (Finset.univ.filter (g.toFun x · ≠ 0)).image θ' ⊆ P →
        (Finset.univ.filter (x · ≠ 0)).image θ =
          (Finset.univ.filter (g.toFun x · ≠ 0)).image θ' := fun x hx hor => by
    obtain ⟨w, hw, rfl⟩ : ∃ w ∈ Q.complex.stdRealization, Function.extend ι w 0 = x := by
      rcases hor with hs | hs
      · exact exists_eq_extend (S := Q.complex) (U := S.complex) hι hfull hx fun i hi =>
          hmemι i (hs (Finset.mem_image_of_mem θ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)))
      · obtain ⟨w, hw, hwx⟩ := exists_eq_extend (S := Q.complex) (U := T.complex) hκ hfull'
          (g.mapsTo hx) fun i hi =>
          (hP i).1 (hs (Finset.mem_image_of_mem θ' (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)))
        exact ⟨w, hw, g.leftInvOn.injOn (hext hι hfull w hw) hx ((hgid w hw).trans hwx)⟩
    rw [hgid w hw, filter_extend_ne_zero hι, filter_extend_ne_zero hκ, Finset.image_image,
      Finset.image_image]
    exact Finset.image_congr fun u _ => (hθ' u).symm
  have hfin : ∀ {k : ℕ} (K : AbstractSimplicialComplex (Fin k)) (η : Fin k ↪ ℕ),
      Pachner.IsFiniteComplex (Pachner.rename η (baseFaces K)) := fun K η =>
    (isFiniteComplex_of_isComplex
      (PreAbstractSimplicialComplex.isComplex_baseFaces K)).rename η
  -- the links at the boundary
  have hlink := isConeable_link_of_fan (P := P) θ fun i hi => by
    obtain ⟨u, rfl⟩ := hmemι i hi
    exact hasBoundaryFan_range (boundary_eq_endsCollar W) hS hι hfull happly θ u
  have hlink' : ∀ u ∈ P, {u} ∈ Pachner.rename θ' (baseFaces T.complex) →
      IsConeable P (Pachner.link (Pachner.rename θ' (baseFaces T.complex)) {u}) := by
    obtain ⟨A, car, car', π, π', p, hπ, hπ', hA, hA', hpos⟩ :=
      exists_positionedSubdivision (P := P) θ θ' g
    refine isConeable_link_of_haveCommonSubdivision
      ⟨A, car', car, π', π, hπ', hπ, hA', hA, fun x hx hor => ?_⟩ (hfin _ θ') (hfin _ θ)
      (boundaryPart_eq_of_plHomeomorph θ θ' g hagree).symm hlink
    rw [hpos.car_eq x hx, hpos.car'_eq x hx] at hor ⊢
    exact (hagree _ (hpos.mem_realization x hx) hor.symm).symm
  -- the chain of changes
  let p : NamedTriangulation W.carrier ℕ := ⟨S, θ⟩
  let p' : NamedTriangulation W.carrier ℕ := ⟨T, θ'⟩
  have hB := isBoundaryVertexSet_range (boundary_eq_endsCollar W) hι hfull happly
  have hB' := isBoundaryVertexSet_range (boundary_eq_endsCollar W) hκ hfull' happly'
  have hlinks : SphereLinks none (2 + 1 + 1) (coned (P : Set ℕ) p.faces) :=
    hPS ▸ sphereLinks_coned_rename hS hB θ
  have hflat : ∀ F : Set (Finset (Option ℕ)), IsFlatOff none F
      (fun _ _ => PUnit.unit : Option ℕ → Option ℕ → PUnit.{1}) :=
    fun _ _ _ _ _ _ _ _ _ _ => Subsingleton.elim _ _
  obtain ⟨C, hC, hCb, -⟩ := exists_coneChain (hfin S.complex θ)
    (hPS ▸ isRelativeCycle_push_signedTuples hB hε θ)
  have hne : ∀ R : TriangulationB W.carrier, Nonempty (Fin R.numVertices) := fun R => by
    by_contra hno
    rw [not_nonempty_iff] at hno
    simpa using (realization_subset_stdSimplex R.complex
      (R.toHomeomorph.symm (Classical.arbitrary W.carrier)).2).2
  have := hne S
  have := hne T
  have : IsManifold (𝓡 2) 1 (X.carrier ⊕ Y.carrier) := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨z, χ, χ', q, C', hcar, hzC, hzC', hC', hch⟩ :=
    exists_labelledChain_transport (P := P) (n := 2 + 1) (by omega) θ θ' g hagree hlink hlink'
      (fun b hb => by
        obtain ⟨⟨s, hs, rfl⟩, hbP⟩ := hb
        rcases hs with rfl | hs
        · simp
        rw [Finset.card_image_of_injective _ θ.injective]
        obtain ⟨r, rfl⟩ : ∃ r : Finset (Fin Q.numVertices), r.image ι = s :=
          ⟨Finset.univ.filter fun u => ι u ∈ s, Finset.ext fun i => by
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨u, hu, e⟩ => e ▸ hu, fun hi =>
              let ⟨u, e⟩ := hmemι i (hbP (Finset.mem_image_of_mem θ hi))
              ⟨u, e.symm ▸ hi, e⟩⟩⟩
        have h2 := hQ.card_le (fun _ => BoundarylessManifold.isInteriorPoint) ((hfull r).1 hs)
        rw [finrank_euclideanSpace_fin] at h2
        rwa [Finset.card_image_of_injective _ hι])
      hlinks (hflat _) (hflat _) (fun _ _ _ => rfl)
      (fun _ _ _ _ _ _ _ _ => ⟨fun _ => 1, fun _ _ _ => rfl, fun _ _ _ => Subsingleton.elim _ _⟩)
      hC
  have hface : ∀ {R : TriangulationB W.carrier} {η : Fin R.numVertices ↪ ℕ}
      {j : Fin Q.numVertices → Fin R.numVertices},
      IsBoundaryVertexSet (m := 2) R (Finset.univ.image j) → (∀ a, η a ∈ P → a ∈ range j) →
      ∀ {b : Finset (Fin R.numVertices)}, b.image η ⊆ P → ∀ y : R.complex.stdRealization,
      (y : Fin R.numVertices → ℝ) ∈ closedFace b →
        R.toHomeomorph y ∈ (𝓡∂ (2 + 1)).boundary W.carrier := fun {R η j} hR hη b hb y hy =>
    (hR y).2 fun a ha => by
      obtain ⟨u, rfl⟩ := hη a (hb (Finset.mem_image_of_mem η
        (AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hy ha)))
      exact Finset.mem_image_of_mem j (Finset.mem_univ u)
  have hinj : Injective (push θ : ((Fin (2 + 1 + 1) → Fin S.numVertices) →₀ ℤ) → _) :=
    Finsupp.mapDomain_injective θ.injective.comp_left
  have hχ : push χ z = signedTuples S ε := hinj (hzC.trans hCb)
  have hχ' : push χ' z = signedTuples T ε' :=
    push_eq_signedTuples_of_homotopy hε hε' hcar.mapDomain_swap (q := g.toFun ∘ q)
      hcar.placed hcar.placed'
      (fun r hr => (hcar.boundary r hr).imp fun b hb => ⟨hface hB hmemι hb.1, hb.2⟩)
      (fun r hr => (hcar.boundary' r hr).imp fun b hb =>
        ⟨hface hB' (fun a => (hP a).1) hb.1, hb.2⟩)
      cc (fun s hs x y hy => by rw [hcc, hy]; exact hcar.linear s hs x) hH hχ
  -- compare the ends of the chain
  have happex : ∀ {r : Finset ℕ}, r ∈ apexFaces (coned (P : Set ℕ) p.faces) ↔
      r ∈ p.faces ∧ r ⊆ P := fun {r} => by
    have e : Finset.eraseNone (insert none (r.image some)) = r := by
      ext
      simp
    show _ ∈ coned _ _ ↔ _
    rw [mem_coned, e]
    exact ⟨fun h => ⟨h.1, Finset.coe_subset.1 (h.2 (Finset.mem_insert_self _ _))⟩,
      fun h => ⟨h.1, fun _ => Finset.coe_subset.2 h.2⟩⟩
  have hsupp : ∀ y, InFaces (apexFaces (coned (P : Set ℕ) p.faces)) (p.coord y) →
      ∀ i, (y : Fin S.numVertices → ℝ) i ≠ 0 → i ∈ range ι := by
    rintro y ⟨r, hr, -, hsupp, -⟩ i hi
    exact hmemι i ((happex.1 hr).2 (by_contra fun h => hi ((p.coord_name y i).symm.trans
      (hsupp _ h))))
  have hbd : ∀ y, p.T.toHomeomorph y ∈ (𝓡∂ (2 + 1)).boundary W.carrier ↔
      InFaces (apexFaces (coned (P : Set ℕ) p.faces)) (p.coord y) := fun y => by
    refine (hB y).trans ⟨fun h => ?_, fun h i hi => ?_⟩
    · obtain ⟨r, hr, hiff, h0, hsum⟩ :=
        (p.inFaces_coord y).exists_support p.isFiniteComplex_faces
      refine ⟨r, happex.2 ⟨hr, fun w hw => ?_⟩, h0, fun w hw => not_not.1 (mt (hiff w).2 hw),
        hsum⟩
      obtain ⟨i, hi⟩ : ∃ i, θ i = w := by
        by_contra hne
        exact (hiff w).1 hw (Function.extend_apply' (f := p.name) _ _ w hne)
      obtain ⟨u, -, hu⟩ := Finset.mem_image.1 (h i ((p.coord_name y i) ▸ hi.symm ▸ (hiff w).1 hw))
      exact Finset.mem_image.2 ⟨u, Finset.mem_univ u, (congrArg θ hu).trans hi⟩
    · obtain ⟨u, rfl⟩ := hsupp y h i hi
      exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
  have hnone : {none} ∈ coned (P : Set ℕ) p.faces :=
    ⟨by simpa using p.isFiniteComplex_faces.empty_mem, fun _ => by simp⟩
  refine Eq.trans ?_ (Eq.trans (IsChangeInvariant.eq_of_labelledChain hv (p := p) (p' := p')
    hch (isFiniteComplex_coned p.isFiniteComplex_faces) hlinks hnone base_coned.symm
    base_coned.symm (isTopCycle_coe hC) (hflat _) hbd ?_ ?_ hε ?_ hε' ?_) ?_)
  · exact congrArg (v T ε') (Subsingleton.elim _ _)
  · -- the same points of the boundary
    intro y y' hy e
    obtain ⟨w, hw, hwy⟩ :=
      exists_eq_extend (S := Q.complex) (U := S.complex) hι hfull y.2 (hsupp y hy)
    refine (happly ⟨w, hw⟩ y fun u => hwy ▸ hι.extend_apply _ _ u).trans
      (happly' ⟨w, hw⟩ y' fun u => ?_).symm
    rw [← p'.coord_name y' (κ u), ← e]
    show p.coord y (θ' (κ u)) = w u
    rw [hθ' u]
    exact (p.coord_name y (ι u)).trans (hwy ▸ hι.extend_apply _ _ u)
  · -- the same order on the edges of the boundary
    intro i j i' j' hi hj hB hij
    obtain ⟨hface, hsub⟩ := happex.1 hB
    obtain ⟨u, rfl⟩ := hmemι i (hsub (Finset.mem_insert_self _ _))
    obtain ⟨w, rfl⟩ := hmemι j (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    obtain rfl : κ u = i' := θ'.injective ((hθ' u).trans hi)
    obtain rfl : κ w = j' := θ'.injective ((hθ' w).trans hj)
    refine hlt u w ((hfull _).1 ?_) hij
    obtain ⟨r, hr, he⟩ := hface
    have he' : r.image θ = ({ι u, ι w} : Finset _).image θ :=
      (show r.image θ = _ from he).trans (by rw [Finset.image_insert, Finset.image_singleton])
    obtain rfl := Finset.image_injective θ.injective he'
    rw [Finset.image_insert, Finset.image_singleton]
    exact hr.resolve_left (Finset.insert_nonempty _ _).ne_empty
  · funext f
    exact (baseChain_apply C f).symm.trans (DFunLike.congr_fun hCb f)
  · funext f
    exact (baseChain_apply C' f).symm.trans (DFunLike.congr_fun (hzC'.symm.trans
      (congrArg (push θ') hχ')) f)
  · exact congrArg (v S ε) (Subsingleton.elim _ _)

variable {τ : OrderedTriangulation X} {τ' : OrderedTriangulation Y}

include hv in
/-- **Topological triangulations of a bordism have the invariant value.**  The value on a
triangulation of any class that restricts to the two ordered triangulations of the ends as full
subcomplexes without edges between them is the value on those of class `C¹`. -/
theorem eq_of_isChangeInvariant_topological (S : BordismTriangulation W τ τ')
    (h : Fin S.toTriangulation.numVertices → Fin S.toTriangulation.numVertices → PUnit.{1})
    {T : TriangulationB W.carrier} {ε : T.Simplex 3 → ℤˣ}
    (hε : IsFundamentalCycle W.orientation (T.signedChain ε))
    {ι₀ : Fin τ.toTriangulation.numVertices → Fin T.numVertices}
    {ι₁ : Fin τ'.toTriangulation.numVertices → Fin T.numVertices}
    (strictMono₀ : StrictMono ι₀) (strictMono₁ : StrictMono ι₁)
    (mem_iff₀ : ∀ s, s.image ι₀ ∈ T.faces ↔ s ∈ τ.toTriangulation.faces)
    (mem_iff₁ : ∀ s, s.image ι₁ ∈ T.faces ↔ s ∈ τ'.toTriangulation.faces)
    (ne : ∀ a b, ι₀ a ≠ ι₁ b) (notMem : ∀ a b, {ι₀ a, ι₁ b} ∉ T.faces)
    (apply₀ : ∀ (y : τ.toTriangulation.complex.stdRealization) (y' : T.complex.stdRealization),
      (∀ v, (y' : Fin T.numVertices → ℝ) (ι₀ v) =
        (y : Fin τ.toTriangulation.numVertices → ℝ) v) →
        T.toHomeomorph y' = W.inEnd (τ.toTriangulation.toHomeomorph y))
    (apply₁ : ∀ (y : τ'.toTriangulation.complex.stdRealization) (y' : T.complex.stdRealization),
      (∀ v, (y' : Fin T.numVertices → ℝ) (ι₁ v) =
        (y : Fin τ'.toTriangulation.numVertices → ℝ) v) →
        T.toHomeomorph y' = W.outEnd (τ'.toTriangulation.toHomeomorph y))
    (h' : Fin T.numVertices → Fin T.numVertices → PUnit.{1}) :
    v T ε h' = v S.toTriangulation S.sign h := by
  classical
  obtain ⟨t, ht, he⟩ := exists_isFull_eq hv S h
  rw [← he]
  rcases isEmpty_or_nonempty W.carrier with hW | hW
  · obtain rfl := eq_of_isEmpty T t.toTriangulation
    refine (congrArg (v t.toTriangulation ε) (Subsingleton.elim _ _)).trans
      (congrArg (fun σ => v t.toTriangulation σ _) (funext fun f => ?_))
    obtain ⟨y, -, -⟩ := TriangulationB.exists_barycentre (T := t.toTriangulation) f.2.1
    exact isEmptyElim (t.toTriangulation.toHomeomorph y)
  obtain ⟨κ, hκ, hκ₀, hκ₁, hfull', happly'⟩ := exists_endsVertex strictMono₀.injective
    strictMono₁.injective mem_iff₀ mem_iff₁ ne notMem apply₀ apply₁
  refine eq_of_endsVertex hv (isOfClass_sum τ.isOfClass τ'.isOfClass) t.isOfClass
    ht.toFullEnds.injective_endsVertex hκ ht.toFullEnds.image_endsVertex_mem_iff hfull'
    ht.toFullEnds.apply_endsVertex happly' (fun u w huw hij => ?_) t.isFundamentalCycle hε _ h'
  rcases (τ.toTriangulation.mem_sum_faces τ'.toTriangulation).1 huw with
    ⟨r, -, er⟩ | ⟨r, -, er⟩
  all_goals
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (er.symm ▸ Finset.mem_insert_self u {w})
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1
      (er.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
  · simp only [FullEndsTriangulation.endsVertex_castAdd] at hij
    rw [hκ₀, hκ₀]
    exact strictMono₀ (ht.toFullEnds.strictMono₀.lt_iff_lt.1 hij)
  · simp only [FullEndsTriangulation.endsVertex_natAdd] at hij
    rw [hκ₁, hκ₁]
    exact strictMono₁ (ht.toFullEnds.strictMono₁.lt_iff_lt.1 hij)

end FieldTheoryResults.Orbifold

end
