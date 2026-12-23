import Mathlib.CategoryTheory.Action

universe u v

structure PreCrossedModule (G : Type u) (C : Type v) [Group G] [Group C] where
  act : G →* MulAut C
  boundary : C →* G
  boundary_act (g : G) (c : C) : boundary (act g c) = g * boundary c * g⁻¹

structure CrossedModule (G : Type u) (C : Type v) [Group G] [Group C]
    extends PreCrossedModule G C where
  peiffer (c c' : C) : act (boundary c) c' = c * c' * c⁻¹
