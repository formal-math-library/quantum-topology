/-
The homology of the cube of a code over the positions with given bits at some strips.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.VertexTransfer

/-!
# The homology of a face of the cube of a code

Fixing the bits at a set of strips cuts out a face of the cube of a code.  Its complex is the cube
of the code in which these strips are resolved accordingly, so it has the homology of that code; at
a vertex this is the code of the vertex.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Theorem 6.3; here
one nice code carries the whole cube.

## Main results

* `FloerAnalysis.Gadget.exists_part_homology_equiv`: the homology of a face.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode)
open CubeComplex (part)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {hc : IsDartCode edge circ} {ι : Type} {o : ι → Fin m × ZMod 4}
  {L k N : ι → ℕ} (h : ∀ j, IsStrip hc (o j) P (L j) (k j) (N j))
  (hdist : Injective fun j => circ ((o j).1, false))

/-- A generator with the chosen bits shows that the kept crossings meet every circle. -/
theorem meetsCircles_keptSet {S : Finset ι} {s : ι → Bool} (x : Gen circ)
    (hx : ∀ j ∈ S, cubePos h x j = s j) : MeetsCircles circ (keptSet hc o L k S s) := by
  intro b p
  obtain ⟨q, hq⟩ := card_eq_one.1 (x.2 b (circ (p, b)))
  obtain ⟨hqx, hqc⟩ := mem_filter.1 (hq.symm ▸ mem_singleton_self q)
  exact ⟨q, (subset_keptSet_iff h).2 hx hqx, hqc⟩

/-- **The homology of a face of the cube**: that of the code with the fixed strips resolved. -/
theorem exists_part_homology_equiv [Fintype ι] (hgood : IsRigidBase edge P) (S : Finset ι)
    (s : ι → Bool) (hK : MeetsCircles circ (keptSet hc o L k S s)) :
    ∃ (m' : ℕ) (e : Fin m' → Fin m) (he : Injective e) (hR : MeetsCircles circ (Set.range e)),
      Set.range e = keptSet hc o L k S s ∧
      IsRigidBase (deleteEdge e hR (hc := hc)) (deleteBase hc e P) ∧
      (IsAdmissibleCode edge P →
        IsAdmissibleCode (deleteEdge e hR (hc := hc)) (deleteBase hc e P)) ∧
      Nonempty (differentialHomology (rowMap (countMatrix
          (isDartCode_deleteEdge (hc := hc) e hR he) (deleteBase hc e P))) ≃ₗ[ZMod 2]
        differentialHomology (part (cubePos h) (rowMap (cubeMatrix h hdist))
          {v | ∀ j ∈ S, v j = s j})) := by
  classical
  obtain ⟨m', e, he, edge', P', hc', o', h', hdist', hr, hfar, hgood', hadm', rfl, -, hmem,
      hcube, -⟩ :=
    exists_vertexCode h hdist (a := fun i => pt hc (o i) (k i)) (b := fun i => pt hc (o i) 0)
      (fun _ => ⟨rfl, rfl⟩) hgood S s hK
  have hR : MeetsCircles circ (Set.range e) := hr ▸ hK
  obtain rfl : edge' = deleteEdge e hR (hc := hc) := funext fun d =>
    liftDart_injective he ((hfar d).trans (lift_deleteEdge (hc := hc) e hR d).symm)
  let E : Gen (fun p : Fin m' × Bool => circ (e p.1, p.2)) ≃
      {x : Gen circ // cubePos h x ∈ {v : ι → Bool | ∀ j ∈ S, v j = s j}} :=
    Equiv.ofBijective (fun x => ⟨liftGen he x, (hmem _).1 ⟨x, rfl⟩⟩)
      ⟨fun x y hxy => liftGen_injective he (congrArg Subtype.val hxy),
        fun y => ((hmem y.1).2 y.2).imp fun _ e => Subtype.ext e⟩
  have hcomm : (Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) E).toLinearMap ∘ₗ
        rowMap (cubeMatrix h' hdist') =
      part (cubePos h) (rowMap (cubeMatrix h hdist)) {v | ∀ j ∈ S, v j = s j} ∘ₗ
        (Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) E).toLinearMap := by
    refine Counts.ext_entries fun a b => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.domLCongr_apply,
      Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_single]
    obtain ⟨b, rfl⟩ := E.surjective b
    rw [Equiv.symm_apply_apply, BDC.component_single_apply, rowMap_single_apply,
      rowMap_single_apply]
    exact (hcube a b).symm
  exact ⟨m', e, he, hR, hr, hgood', hadm',
    ⟨(cubeHomologyEquiv h' hdist').trans (homologyEquivOfEquiv _ hcomm)⟩⟩

end FloerAnalysis.Gadget
