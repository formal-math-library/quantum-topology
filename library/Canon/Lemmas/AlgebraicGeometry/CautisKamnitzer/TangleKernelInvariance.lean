/-
Invariance of the kernel of a tangle from the relations in large ambient spaces.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.KernelClasses
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Ambient.Diagrams

/-!
# Invariance of the kernel of a tangle

If the relations between elementary kernels hold in large ambient spaces, then in every ambient
space that holds all lines of the diagrams, isotopic diagrams have isomorphic kernels and the
kernel of a stack is the convolution of the kernels of its halves: both hold in some larger space,
and the transport from there respects kernels of diagrams and convolution.

## Main results

* `CautisKamnitzer.nonempty_tangleKernel_iso_of_isotopic`
* `CautisKamnitzer.nonempty_tangleKernel_stack_iso`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram

namespace CautisKamnitzer

variable {w : Fin 2 → ℤ} {N : ℕ} {u m v : List Bool}

open TangleDiagram

/-- A stack is no wider than the wider of its halves. -/
theorem width_stack_le {T : TangleDiagram u m} {T' : TangleDiagram m v} (hT : T.width ≤ N)
    (hT' : T'.width ≤ N) : (T.stack T').width ≤ N := by
  have key : ∀ ns : List ℕ, ns.foldr max 0 ≤ N ↔ ∀ k ∈ ns, k ≤ N := fun ns => by
    induction ns with
    | nil => simp
    | cons k ns ih => simp [ih]
  simp only [width, max_le_iff, key, List.mem_map] at hT hT' ⊢
  refine ⟨hT.1, ?_⟩
  rintro k ⟨l, hl, rfl⟩
  exact (List.mem_append.1 hl).elim (fun h => hT.2 _ ⟨l, h, rfl⟩) fun h => hT'.2 _ ⟨l, h, rfl⟩

/-- **Isotopic diagrams have isomorphic kernels in every ambient space that holds them.** -/
theorem nonempty_tangleKernel_iso_of_isotopic (R : EventualKernelRelations w)
    {D D' : TangleDiagram u v} (h : D.Isotopic D') (hD : D.width ≤ N) (hD' : D'.width ≤ N)
    (hv : v.length ≤ N) (hu : u.length ≤ N) :
    Nonempty (tangleKernel w D N hv hu ≅ tangleKernel w D' N hv hu) := by
  obtain ⟨M, hM, hNM⟩ := ((eventually_tangleKernel_iso_of_isotopic R h).and
    (Filter.eventually_ge_atTop N)).exists
  obtain ⟨e⟩ := hM (hv.trans hNM) (hu.trans hNM)
  obtain ⟨a⟩ := nonempty_transport_tangleKernel (w := w) (h := hNM) D hD hv hu
  obtain ⟨b⟩ := nonempty_transport_tangleKernel (w := w) (h := hNM) D' hD' hv hu
  exact ⟨a.symm ≪≫ (ambientTransport w hNM hv _ hu _).mapIso e ≪≫ b⟩

/-- **The kernel of a stack is the convolution of the kernels of its halves in every ambient
space that holds them.** -/
theorem nonempty_tangleKernel_stack_iso (R : EventualKernelRelations w) (T : TangleDiagram u m)
    (T' : TangleDiagram m v) (hT : T.width ≤ N) (hT' : T'.width ≤ N) (hv : v.length ≤ N)
    (hm : m.length ≤ N) (hu : u.length ≤ N) :
    letI := wordOrder m.length
    Nonempty (tangleKernel w (T.stack T') N hv hu ≅
      ((convolution (chartDiagram hv 2 w) (chartDiagram hm 2 w) (chartDiagram hu 2 w)).obj
        (tangleKernel w T N hm hu)).obj (tangleKernel w T' N hv hm)) := by
  let := wordOrder m.length
  obtain ⟨M, hM, hNM⟩ := ((eventually_tangleKernel_stack_iso R T T').and
    (Filter.eventually_ge_atTop N)).exists
  obtain ⟨e⟩ := hM (hv.trans hNM) (hm.trans hNM) (hu.trans hNM)
  obtain ⟨a⟩ := nonempty_transport_tangleKernel (w := w) (h := hNM) (T.stack T')
    (width_stack_le hT hT') hv hu
  obtain ⟨b⟩ := nonempty_transport_tangleKernel (w := w) (h := hNM) T hT hm hu
  obtain ⟨c⟩ := nonempty_transport_tangleKernel (w := w) (h := hNM) T' hT' hv hm
  obtain ⟨d⟩ := nonempty_transport_convolution w hNM hv (hv.trans hNM) hm (hm.trans hNM) hu
    (hu.trans hNM) (tangleKernel w T M (hm.trans hNM) (hu.trans hNM))
    (tangleKernel w T' M (hv.trans hNM) (hm.trans hNM))
  exact ⟨a.symm ≪≫ (ambientTransport w hNM hv _ hu _).mapIso e ≪≫ d ≪≫
    ((convolution (chartDiagram hv 2 w) (chartDiagram hm 2 w) (chartDiagram hu 2 w)).mapIso b).app
      _ ≪≫ ((convolution (chartDiagram hv 2 w) (chartDiagram hm 2 w)
        (chartDiagram hu 2 w)).obj _).mapIso c⟩

end CautisKamnitzer

end
