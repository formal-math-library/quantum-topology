/-
Gluings of triangulated bordisms with full ends.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.GluedBordism
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.GluedTriangulation

/-!
# Gluings of triangulated bordisms with full ends

Two triangulated bordisms with a common end can be glued if one of them has full ends. The gluing
has full ends as soon as the outer parts of a chain have them.

## Main statements

* `DefectTQFT.SmoothedBordism.exists_isGlued`: the gluing exists.
* `DefectTQFT.SmoothedBordism.exists_isGlued_isGlued`: a triangulated bordism between two with full
  ends becomes a part of one with full ends.
-/

open Function

namespace DefectTQFT.SmoothedBordism

variable {m : ℕ} {X Y P : BordismB.ClosedOrientedManifold m} {s : SmoothedTriangulation X}
  {t : SmoothedTriangulation Y} {r : SmoothedTriangulation P} {W₁ : BordismB X Y}
  {W₂ : BordismB Y P} {V : BordismB X P} {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}

/-- Two triangulated bordisms with a common end can be glued if one of them has full ends. -/
theorem exists_isGlued (hG : BordismB.IsGluing W₁ W₂ V j₁ j₂) (u₁ : SmoothedBordism W₁ s t)
    (u₂ : SmoothedBordism W₂ t r)
    (h : u₁.toBordismTriangulation.IsFull ∨ u₂.toBordismTriangulation.IsFull) :
    ∃ (u : SmoothedBordism V s r) (g₁ : _) (g₂ : _), u.IsGlued u₁ u₂ j₁ j₂ g₁ g₂ := by
  obtain ⟨u, g₁, g₂, hu, hin, hout, h₁, h₂⟩ := exists_gluedBordism hG u₁ u₂
    (h.imp (fun h => h.outVertex_reflect) fun h => h.inVertex_reflect)
  exact ⟨u, g₁, g₂, hu, congrFun hin, congrFun hout, h₁, h₂⟩

/-- The gluing of two triangulated bordisms with full ends has full ends. -/
theorem IsGlued.isFull {u₁ : SmoothedBordism W₁ s t} {u₂ : SmoothedBordism W₂ t r}
    {u : SmoothedBordism V s r} {g₁ : _} {g₂ : _} (h : u.IsGlued u₁ u₂ j₁ j₂ g₁ g₂)
    (h₁ : u₁.toBordismTriangulation.IsFull) (h₂ : u₂.toBordismTriangulation.IsFull) :
    u.toBordismTriangulation.IsFull :=
  BordismTriangulation.isFull_of_isAmalgam h.isAmalgam (funext h.inVertex) (funext h.outVertex)
    h₁.ne h₁.inVertex_reflect h₂.ne h₂.outVertex_reflect

/-- The gluing of three triangulated bordisms has full ends if the outer two have them. -/
theorem IsGlued.isFull_of_isGlued {A : BordismB X X} {M G : BordismB X Y} {B : BordismB Y P}
    {j₁ : A.carrier → G.carrier} {j₂ : M.carrier → G.carrier} {k₁ : G.carrier → V.carrier}
    {k₂ : B.carrier → V.carrier} {a : SmoothedBordism A s s} {μ : SmoothedBordism M s t}
    {b : SmoothedBordism B t r} {u : SmoothedBordism G s t} {w : SmoothedBordism V s r} {g₁ : _}
    {g₂ : _} {h₁ : _} {h₂ : _} (hu : u.IsGlued a μ j₁ j₂ g₁ g₂) (hw : w.IsGlued u b k₁ k₂ h₁ h₂)
    (ha : a.toBordismTriangulation.IsFull) (hb : b.toBordismTriangulation.IsFull) :
    w.toBordismTriangulation.IsFull :=
  BordismTriangulation.isFull_of_isAmalgam hw.isAmalgam (funext hw.inVertex) (funext hw.outVertex)
    (BordismTriangulation.ne_of_isAmalgam hu.isAmalgam (funext hu.inVertex) (funext hu.outVertex)
      ha.ne)
    (BordismTriangulation.inVertex_reflect_of_isAmalgam hu.isAmalgam (funext hu.inVertex) ha.ne
      ha.inVertex_reflect) hb.ne hb.outVertex_reflect

end DefectTQFT.SmoothedBordism
