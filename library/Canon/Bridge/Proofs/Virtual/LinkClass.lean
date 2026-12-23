import Canon.Virtual.VirtualLink

/-!
# The virtual link of a Gauss diagram

The class of a Gauss diagram under virtual equivalence is a virtual link.

* `Virtual.linkClass`: the class, as a virtual link.
-/

noncomputable section

namespace Virtual

/-- The Gauss diagrams virtually equivalent to `G`, as a virtual link. -/
def linkClass {n : ℕ} (G : GaussDiagramB n) : VirtualLink n where
  diagrams := {G' | G.VirtualEquiv G'}
  nonempty := ⟨G, .refl G⟩
  mem_iff _ hA _ := ⟨fun hB => .trans _ _ _ (.symm _ _ hA) hB, fun hB => .trans _ _ _ hA hB⟩

/-- The class of every diagram of a virtual link is the virtual link. -/
theorem linkClass_eq {n : ℕ} {V : VirtualLink n} {G : GaussDiagramB n} (hG : G ∈ V.diagrams) :
    linkClass G = V := by
  have e : (linkClass G).diagrams = V.diagrams := Set.ext fun H => (V.mem_iff G hG H).symm
  obtain ⟨s, hs, hm⟩ := V
  change {G' | G.VirtualEquiv G'} = s at e
  subst e
  rfl

end Virtual

end
