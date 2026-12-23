import Canon.CategoryTheory.Monoidal.Spherical.Basic


noncomputable section

namespace CategoryTheory.PivotalIsotopy

open MonoidalCategory PivotalCategory AutonomousSignature AutonomousObjTerm

universe w

variable {S : AutonomousSignature.{w}}

abbrev B (S : AutonomousSignature.{w}) := S.LabelledBoundary pivotalLabels

abbrev Word (S : AutonomousSignature.{w}) := List (S.Obj × ZMod 2)

def lay (x y : B S) (p : Word S) (g : S.Generator (ZMod 2)) (q : Word S)
    (hx : x.word = p ++ g.dom pivotalLabels ++ q) (hy : y.word = p ++ g.cod pivotalLabels ++ q) :
    Quiver.Path x y :=
  Quiver.Hom.toPath (V := B S) (⟨p, g, q, hx, hy⟩ : S.LabelledLayer pivotalLabels x y)

def whisker (p q : Word S) : B S ⥤q B S where
  obj x := ⟨p ++ x.word ++ q⟩
  map {x y} ℓ :=
    let ℓ' : S.LabelledLayer pivotalLabels x y := ℓ
    ⟨p ++ ℓ'.below, ℓ'.gen, ℓ'.above ++ q, by simp [ℓ'.src], by simp [ℓ'.tgt]⟩

def bar (w : Word S) : Word S := (w.map fun a => (a.1, a.2 + 1)).reverse

theorem bar_bar (w : Word S) : bar (bar w) = w := by
  have h : ∀ n : ZMod 2, n + 1 + 1 = n := by decide
  simp [bar, List.map_reverse, Function.comp_def, h]

def nilOf (x y : B S) (h : x.word = y.word) : Quiver.Path x y := by
  cases x; cases y; cases h; exact .nil

def capW : (w : Word S) → (p q : Word S) → (x y : B S) → x.word = p ++ q →
    y.word = p ++ bar w ++ w ++ q → Quiver.Path x y
  | [], p, q, x, y, hx, hy => nilOf x y (by simp [hx, hy, bar])
  | a :: w, p, q, x, y, hx, hy =>
    (capW w p q x ⟨p ++ bar w ++ w ++ q⟩ hx rfl).comp
      (lay _ y (p ++ bar w) (.cap a.1 a.2) (w ++ q) (by simp [Generator.dom])
        (by simp [hy, Generator.cod, bar]))

def cupW : (w : Word S) → (p q : Word S) → (x y : B S) → x.word = p ++ w ++ bar w ++ q →
    y.word = p ++ q → Quiver.Path x y
  | [], p, q, x, y, hx, hy => nilOf x y (by simp [hx, hy, bar])
  | a :: w, p, q, x, y, hx, hy =>
    (cupW w (p ++ [a]) ((a.1, a.2 + 1) :: q) x ⟨p ++ [a] ++ ((a.1, a.2 + 1) :: q)⟩
      (by simp [hx, bar]) rfl).comp
      (lay _ y p (.cup a.1 a.2) q (by simp [Generator.dom]) (by simp [hy, Generator.cod]))

def rot {x y : B S} (P : Quiver.Path x y) (x' y' : B S) (hx : x'.word = bar y.word)
    (hy : y'.word = bar x.word) : Quiver.Path x' y' :=
  (capW x.word [] (bar y.word) x' ((whisker (bar x.word) (bar y.word)).obj x)
      (by simp [hx]) (by simp [whisker])).comp
    (((whisker (bar x.word) (bar y.word)).mapPath P).comp
      (cupW y.word (bar x.word) [] ((whisker (bar x.word) (bar y.word)).obj y) y'
        (by simp [whisker]) (by simp [hy])))

def box (f : S.Hom) : Quiver.Path (⟨(S.dom f).pivotalLabels⟩ : B S) ⟨(S.cod f).pivotalLabels⟩ :=
  lay _ _ [] (.box f) [] (by simp [Generator.dom]) (by simp [Generator.cod])

def fullRot (f : S.Hom) :
    Quiver.Path (⟨(S.dom f).pivotalLabels⟩ : B S) ⟨(S.cod f).pivotalLabels⟩ :=
  rot (rot (box f) ⟨bar (S.cod f).pivotalLabels⟩ ⟨bar (S.dom f).pivotalLabels⟩ rfl rfl) _ _
    (bar_bar _).symm (bar_bar _).symm

def ichL (g h : S.Generator (ZMod 2)) (m : Word S) :
    Quiver.Path (⟨g.dom pivotalLabels ++ m ++ h.dom pivotalLabels⟩ : B S)
      ⟨g.cod pivotalLabels ++ m ++ h.cod pivotalLabels⟩ :=
  (lay _ ⟨g.cod pivotalLabels ++ m ++ h.dom pivotalLabels⟩ [] g (m ++ h.dom pivotalLabels)
      (by simp [List.append_assoc]) (by simp [List.append_assoc])).comp
    (lay _ _ (g.cod pivotalLabels ++ m) h [] (by simp [List.append_assoc])
      (by simp [List.append_assoc]))

def ichR (g h : S.Generator (ZMod 2)) (m : Word S) :
    Quiver.Path (⟨g.dom pivotalLabels ++ m ++ h.dom pivotalLabels⟩ : B S)
      ⟨g.cod pivotalLabels ++ m ++ h.cod pivotalLabels⟩ :=
  (lay _ ⟨g.dom pivotalLabels ++ m ++ h.cod pivotalLabels⟩ (g.dom pivotalLabels ++ m) h []
      (by simp [List.append_assoc]) (by simp [List.append_assoc])).comp
    (lay _ _ [] g (m ++ h.cod pivotalLabels) (by simp [List.append_assoc])
      (by simp [List.append_assoc]))

def zig (x : S.Obj) (n : ZMod 2) : Quiver.Path (⟨[(x, n)]⟩ : B S) ⟨[(x, n)]⟩ :=
  (lay _ ⟨[(x, n), (x, n + 1), (x, n)]⟩ [(x, n)] (.cap x n) []
      (by simp [Generator.dom]) (by simp [Generator.cod])).comp
    (lay _ _ [] (.cup x n) [(x, n)] (by simp [Generator.dom]) (by simp [Generator.cod]))

def zag (x : S.Obj) (n : ZMod 2) : Quiver.Path (⟨[(x, n + 1)]⟩ : B S) ⟨[(x, n + 1)]⟩ :=
  (lay _ ⟨[(x, n + 1), (x, n), (x, n + 1)]⟩ [] (.cap x n) [(x, n + 1)]
      (by simp [Generator.dom]) (by simp [Generator.cod])).comp
    (lay _ _ [(x, n + 1)] (.cup x n) [] (by simp [Generator.dom]) (by simp [Generator.cod]))

end CategoryTheory.PivotalIsotopy
