/-
The degrees on the homologies of the vertices of the cube of a code with strips.
-/
import Canon.Lemmas.FloerAnalysis.ALG.GradedSupport
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.CubeShifts
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.PartHomology
import Canon.Lemmas.FloerAnalysis.BDC.Rigidity.Weights

/-!
# The degrees of the cube of a code

Let every vertex of the cube of a code have a class of torsion generators with relative degrees
that carries the homology of the vertex.  The classes grade the homologies of the vertices, the
map of an edge is homogeneous when the periodic domains at its ends differ in rank, and along a
square from a vertex without periodic domains the two ways shift by the same number.  Such a
class comes from one in the code of the vertex, where no strips are left.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Section 6.

## Main definitions

* `FloerAnalysis.Gadget.IsGradedVertex`: a graded class of generators of a vertex.

## Main results

* `FloerAnalysis.Gadget.exists_isGradedVertex`: a class from the code of the vertex.
* `FloerAnalysis.Gadget.exists_shift`: the map of an edge is homogeneous.
* `FloerAnalysis.Gadget.shift_add_eq`: the two ways round a square have one shift.
* `FloerAnalysis.Gadget.exists_cube_grading`: the degrees of the cube of a diagram.
-/

open Finset Function HeegaardFloer Module

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode)
open CubeComplex (part component)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {hc : IsDartCode edge circ} {ι : Type} [Fintype ι]
  {o : ι → Fin m × ZMod 4} {L k N : ι → ℕ}
  (h : ∀ i, IsStrip hc (o i) P (L i) (k i) (N i))
  (hdist : Injective fun i => circ ((o i).1, false))

/-- The generators at a vertex of the cube. -/
abbrev VertexGen (s : ι → Bool) : Type :=
  {x : Gen circ // cubePos h x ∈ ({s} : Set (ι → Bool))}

/-- The differential of a vertex of the cube. -/
noncomputable abbrev vertexDifferential (s : ι → Bool) :
    (VertexGen h s →₀ ZMod 2) →ₗ[ZMod 2] (VertexGen h s →₀ ZMod 2) :=
  part (cubePos h) (rowMap (cubeMatrix h hdist)) {s}

/-- A class of torsion generators of a vertex with relative degrees, closed under the differential
of the vertex, that carries its homology.  An index is four times a drop of degree. -/
structure IsGradedVertex (a b : ι → Fin m) (s : ι → Bool) (T : Set (VertexGen h s))
    (gr : VertexGen h s → ℤ) : Prop where
  /-- The generators are torsion. -/
  torsion : ∀ x ∈ T, IsTorsion hc P a b s x.1.1
  /-- The function gives the relative degrees. -/
  degree : ∀ x ∈ T, ∀ y ∈ T, HasDegree hc P a b s x.1.1 y.1.1 (4 * (gr x - gr y))
  /-- The differential does not mix the class with the other generators. -/
  closed : ∀ x y, vertexDifferential h hdist s (Finsupp.single x 1) y ≠ 0 → (x ∈ T ↔ y ∈ T)
  /-- The class carries the homology. -/
  carries : ∀ c, vertexDifferential h hdist s c = 0 →
    ∃ c', (∀ x, c' x ≠ 0 → x ∈ T) ∧ vertexDifferential h hdist s c' = 0 ∧
      c' - c ∈ LinearMap.range (vertexDifferential h hdist s)

variable {h hdist} {a b : ι → Fin m} {s t : ι → Bool} {T : Set (VertexGen h s)}
  {T' : Set (VertexGen h t)} {gr : VertexGen h s → ℤ} {gr' : VertexGen h t → ℤ}

/-- An entry of the map between two vertices. -/
theorem component_ne_zero {x : VertexGen h s} {y : VertexGen h t}
    (hxy : component (cubePos h) (rowMap (cubeMatrix h hdist)) {s} {t} (Finsupp.single x 1) y ≠ 0) :
    cubeMatrix h hdist x.1 y.1 ≠ 0 := by
  rwa [BDC.component_single_apply, rowMap_single_apply] at hxy

/-- **A graded class from the code of the vertex**, with the dimensions of its degrees. -/
theorem exists_isGradedVertex (hgood : IsRigidBase edge P) (hadm : IsAdmissibleCode edge P)
    (hab : ∀ i, a i = pt hc (o i) (k i) ∧ b i = pt hc (o i) 0)
    (hK : MeetsCircles circ (keptSet hc o L k univ s)) {d : ℤ → ℕ} {r : ℕ}
    (hvertex : ∀ (m' : ℕ) (e : Fin m' → Fin m), Injective e →
      ∀ hR : MeetsCircles circ (Set.range e), Set.range e = keptSet hc o L k univ s →
      ∀ hc' : IsDartCode (deleteEdge e hR (hc := hc)) fun p => circ (e p.1, p.2),
      IsRigidBase (deleteEdge e hR (hc := hc)) (deleteBase hc e P) →
      IsAdmissibleCode (deleteEdge e hR (hc := hc)) (deleteBase hc e P) →
      finrank ℤ (periodicDomains (deleteEdge e hR (hc := hc)) (deleteBase hc e P)
        (ι := Empty) isEmptyElim isEmptyElim isEmptyElim) = r ∧
      ∃ (T : Set (Gen fun p : Fin m' × Bool => circ (e p.1, p.2)))
        (gr : Gen (fun p : Fin m' × Bool => circ (e p.1, p.2)) → ℤ),
        T.Nonempty ∧
        (∀ x ∈ T, ∀ y ∈ T, ∀ F, IsDomain (deleteEdge e hR (hc := hc)) (deleteBase hc e P) F
            x.1 y.1 → DartMap.indexSum (CodeDarts.codeMap hc') (fun d => d.1 ∈ x.1)
              (fun d => d.1 ∈ y.1) F = 4 * (gr x - gr y)) ∧
        (∀ x ∈ T, ∀ y ∈ T, ∃ F,
          IsDomain (deleteEdge e hR (hc := hc)) (deleteBase hc e P) F x.1 y.1) ∧
        (∀ x y F, IsDomain (deleteEdge e hR (hc := hc)) (deleteBase hc e P) F x.1 y.1 →
          (x ∈ T ↔ y ∈ T)) ∧
        (∀ c, rowMap (countMatrix hc' (deleteBase hc e P)) c = 0 →
          ∃ c', (∀ x, c' x ≠ 0 → x ∈ T) ∧ rowMap (countMatrix hc' (deleteBase hc e P)) c' = 0 ∧
            c' - c ∈ LinearMap.range (rowMap (countMatrix hc' (deleteBase hc e P)))) ∧
        DirectSum.IsInternal (degreePart (rowMap (countMatrix hc' (deleteBase hc e P))) T gr) ∧
        Module.Finite (ZMod 2)
          (differentialHomology (rowMap (countMatrix hc' (deleteBase hc e P)))) ∧
        ∀ j, finrank (ZMod 2)
          (degreePart (rowMap (countMatrix hc' (deleteBase hc e P))) T gr j) = d j) :
    finrank ℤ (periodicDomains edge P a b s) = r ∧
      ∃ T gr, IsGradedVertex h hdist a b s T gr ∧
        DirectSum.IsInternal (degreePart (vertexDifferential h hdist s) T gr) ∧
        Module.Finite (ZMod 2) (differentialHomology (vertexDifferential h hdist s)) ∧
        ∀ j, finrank (ZMod 2) (degreePart (vertexDifferential h hdist s) T gr j) = d j := by
  classical
  obtain ⟨m', e, he, edge', P', hc', o', h', hdist', hr, hfar, hgood', hadm', rfl, -,
      hmem, hcube, htr⟩ :=
    exists_vertexCode h hdist hab hgood univ s hK
  have hR : MeetsCircles circ (Set.range e) := hr ▸ hK
  obtain rfl : edge' = deleteEdge e hR (hc := hc) := funext fun d =>
    liftDart_injective he ((hfar d).trans (lift_deleteEdge (hc := hc) e hR d).symm)
  have : IsEmpty {j // j ∉ (univ : Finset ι)} := ⟨fun j => j.2 (mem_univ _)⟩
  have hT := htr s fun j _ => rfl
  obtain ⟨hrank, T, gr, ⟨z, -⟩, hdeg, hjoin, hclosed, hsupp, hint, hfin, hdim⟩ :=
    hvertex m' e he hR hr hc' hgood' (hadm' hadm)
  refine ⟨?_, ?_⟩
  · rw [hT.rank z.2, ← hrank,
      ← finrank_periodicDomains_comp_equiv (Equiv.equivOfIsEmpty Empty {j // j ∉ univ})]
    rw [Subsingleton.elim ((fun j : {j // j ∉ univ} => pt hc' (o' j) (k j.1)) ∘ _) isEmptyElim,
      Subsingleton.elim ((fun j : {j // j ∉ univ} => pt hc' (o' j) 0) ∘ _) isEmptyElim,
      Subsingleton.elim ((fun j : {j // j ∉ univ} => s j.1) ∘ _) isEmptyElim]
  let E : Gen (fun p : Fin m' × Bool => circ (e p.1, p.2)) ≃ VertexGen h s :=
    Equiv.ofBijective (fun x => ⟨liftGen he x, Set.mem_singleton_iff.2
        (funext fun j => (hmem _).1 ⟨x, rfl⟩ j (mem_univ j))⟩)
      ⟨fun x y hxy => liftGen_injective he (congrArg Subtype.val hxy),
        fun y => ((hmem y.1).2 fun j _ => congrFun (Set.mem_singleton_iff.1 y.2) j).imp
          fun _ e => Subtype.ext e⟩
  have hM : cubeMatrix h' hdist' = countMatrix hc' (deleteBase hc e P) :=
    cubeMatrix_of_isEmpty h' hdist'
  have hcomm : (Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) E).toLinearMap ∘ₗ
        rowMap (countMatrix hc' (deleteBase hc e P)) =
      vertexDifferential h hdist s ∘ₗ
        (Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) E).toLinearMap := by
    refine Counts.ext_entries fun a b => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.domLCongr_apply,
      Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_single]
    obtain ⟨b, rfl⟩ := E.surjective b
    rw [Equiv.symm_apply_apply, BDC.component_single_apply, rowMap_single_apply,
      rowMap_single_apply, ← hM]
    exact (hcube a b).symm
  have hentry : ∀ x y, vertexDifferential h hdist s (Finsupp.single (E x) 1) (E y) ≠ 0 →
      ∃ F, IsDomain (deleteEdge e hR (hc := hc)) (deleteBase hc e P) F x.1 y.1 := fun x y hxy => by
    rw [BDC.component_single_apply, rowMap_single_apply] at hxy
    change cubeMatrix h hdist (liftGen he x) (liftGen he y) ≠ 0 at hxy
    rw [hcube, hM] at hxy
    obtain ⟨F, hF⟩ : (indexOne hc' (deleteBase hc e P) x.1 y.1).Nonempty := by
      by_contra h0
      exact hxy (by simp [countMatrix, Set.not_nonempty_iff_eq_empty.1 h0])
    exact ⟨F, hF.1⟩
  let H := homologyEquivOfEquiv _ hcomm
  have hpart : ∀ j, (degreePart (rowMap (countMatrix hc' (deleteBase hc e P))) T gr j).map
      H.toLinearMap = degreePart (vertexDifferential h hdist s) (E '' T) (gr ∘ E.symm) j := by
    intro j
    conv_lhs => rw [show T = E ⁻¹' (E '' T) from (Set.preimage_image_eq _ E.injective).symm,
      show gr = (gr ∘ E.symm) ∘ E from funext fun x => by simp]
    exact map_degreePart_equiv E hcomm _ _ j
  refine ⟨E '' T, gr ∘ E.symm, ⟨?_, ?_, ?_, ?_⟩, ?_, H.finiteDimensional, fun j => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine (hT.torsion x.2).2 (isTorsion_iff_of_isEmpty.2 fun q hq => ?_)
    rw [hdeg x hx x hx q (isVertexDomain_iff_isDomain.1
      ((isVertexDomain_iff_isDomain (ι := Empty) (a := isEmptyElim) (b := isEmptyElim)
        (s := isEmptyElim) (w := isEmptyElim)).2 hq |>.loop x.1)), sub_self, mul_zero]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine (hT.degree x.2 y.2 _).2 (hasDegree_iff_of_isEmpty.2 ?_)
    obtain ⟨F, hF⟩ := hjoin x hx y hy
    exact ⟨F, hF, by simpa using hdeg x hx y hy F hF⟩
  · intro x y hxy
    obtain ⟨x, rfl⟩ := E.surjective x
    obtain ⟨y, rfl⟩ := E.surjective y
    obtain ⟨F, hF⟩ := hentry x y hxy
    simpa [E.injective.mem_set_image] using hclosed x y F hF
  · intro c hc₀
    let D := Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) E
    have hD : ∀ v, D (rowMap (countMatrix hc' (deleteBase hc e P)) v) =
        vertexDifferential h hdist s (D v) := fun v => LinearMap.congr_fun hcomm v
    obtain ⟨c₁, hc₁, hd₁, v, hv⟩ := hsupp (D.symm c) (D.injective (by
      rw [hD, D.apply_symm_apply, hc₀, map_zero]))
    refine ⟨D c₁, fun x hx => ⟨E.symm x, hc₁ _ ?_, E.apply_symm_apply x⟩,
      by rw [← hD, hd₁, map_zero],
      ⟨D v, by rw [← hD, hv, map_sub, D.apply_symm_apply]⟩⟩
    simpa [D, Finsupp.equivMapDomain_apply] using hx
  · rw [show degreePart (vertexDifferential h hdist s) (E '' T) (gr ∘ E.symm) = fun j =>
      (degreePart (rowMap (countMatrix hc' (deleteBase hc e P))) T gr j).map H.toLinearMap from
      funext fun j => (hpart j).symm]
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hint ⊢
    refine ⟨hint.1.map_orderIso (Submodule.orderIsoMapComap H), ?_⟩
    rw [← Submodule.map_iSup, hint.2, Submodule.map_top, LinearEquiv.range]
  · rw [← hpart, LinearEquiv.finrank_map_eq, hdim]


section Edge

variable (hgood : IsRigidBase edge P) (hab : ∀ i, a i = pt hc (o i) (k i) ∧ b i = pt hc (o i) 0)
include hgood hab

/-- **The map of an edge shifts the degrees by one number.** -/
theorem exists_shift [DecidableEq ι] (H : IsGradedVertex h hdist a b s T gr)
    (H' : IsGradedVertex h hdist a b t T' gr') {l : ι} (hs : s l = false)
    (ht : t = update s l true)
    (hrank : finrank ℤ (periodicDomains edge P a b s) ≠ finrank ℤ (periodicDomains edge P a b t)) :
    ∃ σ, ∀ x ∈ T, ∀ y ∈ T', component (cubePos h) (rowMap (cubeMatrix h hdist)) {s} {t}
      (Finsupp.single x 1) y ≠ 0 → gr' y = gr x + σ := by
  subst ht
  by_cases he : ∃ x ∈ T, ∃ y ∈ T', component (cubePos h) (rowMap (cubeMatrix h hdist)) {s}
      {update s l true} (Finsupp.single x 1) y ≠ 0
  · obtain ⟨x, hx, y, hy, hxy⟩ := he
    refine ⟨gr' y - gr x, fun x' hx' y' hy' hxy' => ?_⟩
    have e := degree_eq_of_cubeMatrix h hdist hgood hab hs x.2 x'.2 y.2 y'.2
      (component_ne_zero hxy) (component_ne_zero hxy') (H.degree x hx x' hx')
      (H'.degree y hy y' hy') (H.torsion x hx) (H'.torsion y hy) hrank
    omega
  · exact ⟨0, fun x hx y hy hxy => absurd ⟨x, hx, y, hy, hxy⟩ he⟩

omit hgood hab in
/-- A shift of a map that does not vanish is the rise of an entry. -/
theorem exists_entry_of_isShift [DecidableEq ι] (H' : IsGradedVertex h hdist a b t T' gr')
    {hf : component (cubePos h) (rowMap (cubeMatrix h hdist)) {s} {t} ∘ₗ
        vertexDifferential h hdist s =
      vertexDifferential h hdist t ∘ₗ component (cubePos h) (rowMap (cubeMatrix h hdist)) {s} {t}}
    {σ₀ σ : ℤ}
    (h₀ : ∀ x ∈ T, ∀ y ∈ T', component (cubePos h) (rowMap (cubeMatrix h hdist)) {s} {t}
      (Finsupp.single x 1) y ≠ 0 → gr' y = gr x + σ₀)
    (hP : iSup (degreePart (vertexDifferential h hdist s) T gr) = ⊤)
    (hQ : iSupIndep (degreePart (vertexDifferential h hdist t) T' gr'))
    (hne : homologyMap (component (cubePos h) (rowMap (cubeMatrix h hdist)) {s} {t}) hf ≠ 0)
    (hσ : Rigidity.IsShift
      (homologyMap (component (cubePos h) (rowMap (cubeMatrix h hdist)) {s} {t}) hf)
      (degreePart (vertexDifferential h hdist s) T gr)
      (degreePart (vertexDifferential h hdist t) T' gr') σ) :
    ∃ x ∈ T, ∃ y ∈ T', cubeMatrix h hdist x.1 y.1 ≠ 0 ∧ gr' y = gr x + σ := by
  classical
  have h0' : Rigidity.IsShift
      (homologyMap (component (cubePos h) (rowMap (cubeMatrix h hdist)) {s} {t}) hf)
      (degreePart (vertexDifferential h hdist s) T gr)
      (degreePart (vertexDifferential h hdist t) T' gr') σ₀ := fun j =>
    map_degreePart_le H'.closed H'.carries _ hf h₀ j
  obtain rfl := hσ.unique h0' hP hQ hne
  obtain ⟨j, c, hc, hcne⟩ : ∃ j, ∃ c ∈ degreePart (vertexDifferential h hdist s) T gr j,
      homologyMap (component (cubePos h) (rowMap (cubeMatrix h hdist)) {s} {t}) hf c ≠ 0 := by
    by_contra hno
    push Not at hno
    refine hne (LinearMap.ker_eq_top.1 (eq_top_iff.2 ?_))
    rw [← hP]
    exact iSup_le fun j c hc => hno j c hc
  obtain ⟨x, hx, y, hy, -, hxy⟩ :=
    exists_entry_of_homologyMap_ne_zero H'.closed H'.carries _ hf hc hcne
  exact ⟨x, hx, y, hy, component_ne_zero hxy, h₀ x hx y hy hxy⟩

/-- **The two ways round a square shift by the same number**, from a vertex without periodic
domains through two vertices with some. -/
theorem shift_add_eq [DecidableEq ι] {l₀ l₁ : ι} (hl : l₀ ≠ l₁) {u v w : ι → Bool}
    (hs₀ : s l₀ = false) (hs₁ : s l₁ = false) (hu : u = update s l₀ true)
    (hv : v = update s l₁ true) (hw : w = update (update s l₀ true) l₁ true)
    {Tu : Set (VertexGen h u)} {gu : VertexGen h u → ℤ} {Tv : Set (VertexGen h v)}
    {gv : VertexGen h v → ℤ} {Tw : Set (VertexGen h w)} {gw : VertexGen h w → ℤ}
    (H : IsGradedVertex h hdist a b s T gr) (Hu : IsGradedVertex h hdist a b u Tu gu)
    (Hv : IsGradedVertex h hdist a b v Tv gv) (Hw : IsGradedVertex h hdist a b w Tw gw)
    (hzero : finrank ℤ (periodicDomains edge P a b s) = 0)
    (hne₁ : finrank ℤ (periodicDomains edge P a b u) ≠ 0)
    (hne₂ : finrank ℤ (periodicDomains edge P a b v) ≠ 0) {σ τ σ' τ' : ℤ}
    (hσ : ∃ x ∈ T, ∃ y ∈ Tu, cubeMatrix h hdist x.1 y.1 ≠ 0 ∧ gu y = gr x + σ)
    (hτ : ∃ y ∈ Tu, ∃ z ∈ Tw, cubeMatrix h hdist y.1 z.1 ≠ 0 ∧ gw z = gu y + τ)
    (hσ' : ∃ x ∈ T, ∃ y ∈ Tv, cubeMatrix h hdist x.1 y.1 ≠ 0 ∧ gv y = gr x + σ')
    (hτ' : ∃ y ∈ Tv, ∃ z ∈ Tw, cubeMatrix h hdist y.1 z.1 ≠ 0 ∧ gw z = gv y + τ') :
    σ + τ = σ' + τ' := by
  subst hu hv hw
  obtain ⟨x, hx, y, hy, hxy, e₁⟩ := hσ
  obtain ⟨y', hy', z, hz, hyz, e₂⟩ := hτ
  obtain ⟨x', hx', p, hp, hxp, e₃⟩ := hσ'
  obtain ⟨p', hp', z', hz', hpz, e₄⟩ := hτ'
  have e := degree_square_of_cubeMatrix h hdist hgood hab hl hs₀ hs₁ x.2 x'.2 y.2 y'.2 p.2 p'.2
    z.2 z'.2 hxy hyz hxp hpz (H.degree x hx x' hx') (Hu.degree y hy y' hy')
    (Hv.degree p hp p' hp') (Hw.degree z hz z' hz') (Hu.torsion y' hy') (Hv.torsion p' hp')
    hzero hne₁ hne₂
  omega

end Edge

section Diagram

open Diagram Diagram.PD Rigidity

/-- **The degrees of the cube of a diagram**: in the form of the properties of a graded cube. -/
theorem exists_cube_grading {E : Diagram.PD} {o : E.Crossing → Fin m × ZMod 4}
    {L k N : E.Crossing → ℕ} {h : ∀ i, IsStrip hc (o i) P (L i) (k i) (N i)}
    {hdist : Injective fun i => circ ((o i).1, false)} (hgood : IsRigidBase edge P)
    {a b : E.Crossing → Fin m} (hab : ∀ i, a i = pt hc (o i) (k i) ∧ b i = pt hc (o i) 0)
    (hv : ∀ s : E.State, finrank ℤ (periodicDomains edge P a b s) = circles s - 1 ∧
      ∃ T gr, IsGradedVertex h hdist a b s T gr ∧
        DirectSum.IsInternal (degreePart (vertexDifferential h hdist s) T gr) ∧
        Module.Finite (ZMod 2) (differentialHomology (vertexDifferential h hdist s)) ∧
        ∀ j : ℤ, finrank (ZMod 2) (degreePart (vertexDifferential h hdist s) T gr j) =
          if 0 ≤ j then (circles s - 1).choose j.toNat else 0)
    (F : ∀ s t : E.State, differentialHomology (vertexDifferential h hdist s) →ₗ[ZMod 2]
      differentialHomology (vertexDifferential h hdist t))
    (hF : ∀ s c, s c = false → ∃ hf,
      F s (toggle s c) = homologyMap
        (component (cubePos h) (rowMap (cubeMatrix h hdist)) {s} {toggle s c}) hf) :
    ∃ P₀ : ∀ s : E.State, ℤ → Submodule (ZMod 2)
        (differentialHomology (vertexDifferential h hdist s)),
      (∀ s, Module.Finite (ZMod 2) (differentialHomology (vertexDifferential h hdist s))) ∧
      (∀ s, DirectSum.IsInternal (P₀ s)) ∧
      (∀ s j, finrank (ZMod 2) (P₀ s j) =
        if 0 ≤ j then (circles s - 1).choose j.toNat else 0) ∧
      (∀ s c, s c = false →
        ∃ σ, IsShift (F s (toggle s c)) (P₀ s) (P₀ (toggle s c)) σ) ∧
      ((∀ s c, s c = false → ¬ E.IsSelfMeet s c → Surjective (F s (toggle s c))) →
        (∀ s c, s c = false → E.IsSelfMeet s c → Injective (F s (toggle s c))) →
        ∀ s a b, s a = false → s b = false → circles s = 1 → Interlace s a b →
          ∀ σ τ σ' τ' : ℤ, IsShift (F s (toggle s a)) (P₀ s) (P₀ (toggle s a)) σ →
            IsShift (F (toggle s a) (toggle (toggle s a) b)) (P₀ (toggle s a))
              (P₀ (toggle (toggle s a) b)) τ →
            IsShift (F s (toggle s b)) (P₀ s) (P₀ (toggle s b)) σ' →
            IsShift (F (toggle s b) (toggle (toggle s a) b)) (P₀ (toggle s b))
              (P₀ (toggle (toggle s a) b)) τ' → σ + τ = σ' + τ') := by
  classical
  choose hrank T gr hT hint hfin hdim using hv
  have htog : ∀ (s : E.State) c, s c = false → toggle s c = update s c true := fun s c hsc =>
    funext fun j => by
      rcases eq_or_ne j c with rfl | hj
      · rw [toggle_self, update_self, hsc]; rfl
      · rw [toggle_of_ne s hj, update_of_ne hj]
  have hcirc : ∀ (s : E.State) c, 1 ≤ circles s ∧
      (circles (toggle s c) = circles s + 1 ∨ circles (toggle s c) + 1 = circles s) := fun s c =>
    ⟨Fintype.card_pos_iff.2 ⟨E.dartCircle s (c, 0)⟩,
      (card_circle_toggle s c).imp And.right And.right⟩
  have hsh : ∀ s c, s c = false → ∃ σ, ∀ x ∈ T s, ∀ y ∈ T (toggle s c),
      component (cubePos h) (rowMap (cubeMatrix h hdist)) {s} {toggle s c}
        (Finsupp.single x 1) y ≠ 0 → gr (toggle s c) y = gr s x + σ := fun s c hsc => by
    refine exists_shift hgood hab (hT s) (hT _) hsc (htog s c hsc) ?_
    rw [hrank, hrank]
    have := hcirc s c
    have := hcirc (toggle s c) c
    omega
  refine ⟨fun s => degreePart (vertexDifferential h hdist s) (T s) (gr s), hfin, hint, hdim,
    fun s c hsc => ?_, fun hsurj hinj s i j hi hj hs hij σ τ σ' τ' hσ hτ hσ' hτ' => ?_⟩
  · obtain ⟨hf, e⟩ := hF s c hsc
    obtain ⟨σ, hσ⟩ := hsh s c hsc
    exact ⟨σ, fun d => e ▸ map_degreePart_le (hT _).closed (hT _).carries _ hf hσ d⟩
  have pos : ∀ s : E.State, ∃ v : differentialHomology (vertexDifferential h hdist s), v ≠ 0 :=
    fun s => by
      by_contra hno
      push Not at hno
      have e0 := hdim s 0
      rw [show degreePart (vertexDifferential h hdist s) (T s) (gr s) 0 = ⊥ from
        (Submodule.eq_bot_iff _).2 fun v _ => hno v] at e0
      simp at e0
  have hne : ∀ s c, s c = false → F s (toggle s c) ≠ 0 := fun s c hsc e0 => by
    by_cases hm : E.IsSelfMeet s c
    · obtain ⟨v, hv⟩ := pos s
      exact hv (hinj s c hsc hm (by simp [e0]))
    · obtain ⟨v, hv⟩ := pos (toggle s c)
      obtain ⟨u, rfl⟩ := hsurj s c hsc hm v
      exact hv (by simp [e0])
  have key : ∀ s c, s c = false → ∀ {ρ : ℤ}, IsShift (F s (toggle s c))
      (degreePart (vertexDifferential h hdist s) (T s) (gr s))
      (degreePart (vertexDifferential h hdist (toggle s c)) (T _) (gr _)) ρ →
      ∃ x ∈ T s, ∃ y ∈ T (toggle s c), cubeMatrix h hdist x.1 y.1 ≠ 0 ∧
        gr (toggle s c) y = gr s x + ρ := fun s c hsc {ρ} hρ => by
    obtain ⟨hf, e⟩ := hF s c hsc
    obtain ⟨σ₀, h₀⟩ := hsh s c hsc
    rw [e] at hρ
    exact exists_entry_of_isShift (hT _) h₀ (hint s).submodule_iSup_eq_top
      (hint _).submodule_iSupIndep (e ▸ hne s c hsc) hρ
  have hji : toggle s j i = false := (toggle_of_ne s hij.1).trans hi
  have hij' : toggle s i j = false := (toggle_of_ne s hij.1.symm).trans hj
  have hτ'' : IsShift (F (toggle s j) (toggle (toggle s j) i))
      (degreePart (vertexDifferential h hdist (toggle s j)) (T _) (gr _))
      (degreePart (vertexDifferential h hdist (toggle (toggle s j) i)) (T _) (gr _)) τ' := by
    rw [toggle_comm s j i]
    exact hτ'
  refine shift_add_eq hgood hab hij.1 hi hj (htog s i hi) (htog s j hj)
    ((htog _ j hij').trans (by rw [htog s i hi])) (hT s) (hT _) (hT _) (hT _) ?_ ?_ ?_
    (key s i hi hσ) (key _ j hij' hτ) (key s j hj hσ') ?_
  · rw [hrank, hs]
  · rw [hrank]
    have := hcirc s i
    have := hcirc (toggle s i) i
    omega
  · rw [hrank]
    have := hcirc s j
    have := hcirc (toggle s j) j
    omega
  · rw [toggle_comm s i j]
    exact key _ i hji hτ''

end Diagram

end FloerAnalysis.Gadget
