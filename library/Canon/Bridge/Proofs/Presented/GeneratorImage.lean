/-
Maps of diagrams given by the images of the generators.
-/
import Canon.Bridge.Proofs.Presented.DiagramMap

/-!
# Maps of diagrams given on generators

Images of the generators of a `Canon.TwoPresentation` among the combinations of layers of a
`PresentedBicategory`, one for every object to the right, extend slice by slice to all
combinations of slices. Interchange of two slices goes to the interchange law, so the extension
is a map of diagrams as soon as the given relations go to the ideal.

## Main definitions

* `Canon.TwoPresentation.GeneratorImage`: the data.
* `Canon.TwoPresentation.GeneratorImage.toDiagramMap`: the map of diagrams.

## Main statements

* `Canon.TwoPresentation.GeneratorImage.respectsDegree`: degrees need only be checked on
  generators.
-/

noncomputable section

namespace Canon

universe w u₁ u₂ u₃

namespace TwoPresentation

open GradedTwoQuiver

/-- Images of the generators with a given object to their right among the combinations of
layers. -/
structure GeneratorImage {k L' X' Γ : Type*} [CommRing k] [AddCommGroup X'] [AddCommGroup Γ]
    (S : TwoPresentation.{w} k L' X' Γ) {X : Type u₁} {L : Type u₂} {G : Type u₃}
    (act : L → X → X) (reg : G → X) (dom cod : G → List L) where
  /-- The image of an object. -/
  obj : X' → X
  /-- The image of a letter. -/
  letter : L' → L
  act_obj : ∀ l x, act (letter l) (obj x) = obj (x + S.quiver.weight l)
  /-- The image of a generator with the given object to its right. -/
  map : X' → S.quiver.Gen → PresentedBicategory.PreCell k L G
  map_mem : ∀ x g, map x g ∈ PresentedBicategory.cells k act reg dom cod (obj x)
    ((S.quiver.source g).map letter) ((S.quiver.target g).map letter)

namespace GeneratorImage

open PresentedBicategory

variable {k L' X' Γ : Type*} [CommRing k] [AddCommGroup X'] [AddCommGroup Γ]
  {S : TwoPresentation.{w} k L' X' Γ} {X : Type u₁} {L : Type u₂} {G : Type u₃}
  {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  (F : GeneratorImage S act reg dom cod) {lam : X'} {x y : List L'}

/-- The image of a combination of slices, slice by slice. -/
def onDiagrams (lam : X') : S.quiver.DiagramAlgebra k →ₐ[k] PreCell k L G :=
  MonoidAlgebra.lift k _ _ (FreeMonoid.lift fun s : S.quiver.Slice =>
    whisk k (s.left.map F.letter) (s.right.map F.letter)
      (F.map (lam + S.quiver.pathWeight s.right) s.gen))

/-- The image of a slice. -/
lemma onDiagrams_slice (lam : X') (l : List L') (g : S.quiver.Gen) (r : List L') :
    F.onDiagrams lam (S.quiver.slice k l g r) =
      whisk k (l.map F.letter) (r.map F.letter) (F.map (lam + S.quiver.pathWeight r) g) := by
  simp [onDiagrams, GradedTwoQuiver.slice, MonoidAlgebra.lift_single]

/-- Adding strands goes to whiskering. -/
lemma onDiagrams_whisker (lam : X') (u v : List L') (a : S.quiver.DiagramAlgebra k) :
    F.onDiagrams lam (S.quiver.whisker k u v a) =
      whisk k (u.map F.letter) (v.map F.letter)
        (F.onDiagrams (lam + S.quiver.pathWeight v) a) := by
  refine congrFun (congrArg DFunLike.coe (?_ : (F.onDiagrams lam).comp (S.quiver.whisker k u v) =
    (whisk k (u.map F.letter) (v.map F.letter)).comp
      (F.onDiagrams (lam + S.quiver.pathWeight v)))) a
  refine MonoidAlgebra.algHom_ext' (FreeMonoid.hom_eq fun s => ?_) (by ext)
  show F.onDiagrams lam (S.quiver.whisker k u v (S.quiver.slice k s.left s.gen s.right)) =
    whisk k _ _ (F.onDiagrams _ (S.quiver.slice k s.left s.gen s.right))
  simp [whisker_slice, onDiagrams_slice, whisk_whisk, add_assoc,
    add_comm (S.quiver.pathWeight s.right)]

/-- The image of a word leads to the image of the object it leads to. -/
lemma wordAct_map (lam : X') (x : List L') :
    wordAct act (x.map F.letter) (F.obj lam) = F.obj (lam + S.quiver.pathWeight x) := by
  induction x with
  | nil => simp
  | cons l x ih =>
    show act (F.letter l) (wordAct act (x.map F.letter) (F.obj lam)) = _
    rw [ih, F.act_obj, GradedTwoQuiver.pathWeight_cons, add_assoc,
      add_comm (S.quiver.pathWeight x)]

/-- Diagrams go to combinations of diagrams. -/
lemma onDiagrams_mem_cells {a : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.diagrams k x y) :
    F.onDiagrams lam a ∈ cells k act reg dom cod (F.obj lam) (x.map F.letter)
      (y.map F.letter) := by
  rw [GradedTwoQuiver.diagrams, MonoidAlgebra.supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | zero => simp
  | add e e' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c e _ h => rw [map_smul]; exact Submodule.smul_mem _ c h
  | mem e he =>
    obtain ⟨p, hp, rfl⟩ := he
    revert hp
    suffices ∀ (q : List S.quiver.Slice) (x : List L'), GradedTwoQuiver.IsDiagram x q y →
        F.onDiagrams lam (MonoidAlgebra.single (FreeMonoid.ofList q) 1) ∈
          cells k act reg dom cod (F.obj lam) (x.map F.letter) (y.map F.letter) from
      fun hp => this (FreeMonoid.toList p) x hp
    intro q
    induction q with
    | nil =>
      rintro x rfl
      rw [show MonoidAlgebra.single (FreeMonoid.ofList []) (1 : k) =
        (1 : S.quiver.DiagramAlgebra k) from rfl, map_one]
      exact one_mem_cells _ _
    | cons s q ih =>
      rintro x ⟨rfl, hq⟩
      rw [single_cons, map_mul, onDiagrams_slice]
      refine mul_mem_cells ?_ (ih _ hq)
      exact Hom₂.whisk_mem_cells_of_eq _ _ (F.wordAct_map lam s.right)
        (by simp [Slice.source]) (by simp [Slice.target]) (F.map_mem _ _)

variable {R : X → List L → List L → Set (PreCell k L G)}

variable (hrel : ∀ (z : X') (s t : List L') (r : S.quiver.DiagramAlgebra k), S.relation z s t r →
  F.onDiagrams z r ∈ ideal k act reg dom cod R (F.obj z) (s.map F.letter) (t.map F.letter))

include hrel in
/-- The interchange and the given relations go to the ideal. -/
lemma onDiagrams_localRelation {z : X'} {s t : List L'} {r : S.quiver.DiagramAlgebra k}
    (hr : S.LocalRelation z s t r) :
    F.onDiagrams z r ∈
      ideal k act reg dom cod R (F.obj z) (s.map F.letter) (t.map F.letter) := by
  cases hr with
  | given h => exact hrel _ _ _ _ h
  | interchange g h m =>
    have hw : wordAct act (m.map F.letter)
        (wordAct act ((S.quiver.source h).map F.letter) (F.obj z)) =
          F.obj (z + S.quiver.pathWeight (m ++ S.quiver.source h)) := by
      rw [← F.wordAct_map, List.map_append, wordAct_append]
    have hn := whisk_mem_cells (u := []) (v := m.map F.letter)
      (a := wordAct act ((S.quiver.source h).map F.letter) (F.obj z))
      (m := F.map (z + S.quiver.pathWeight (m ++ S.quiver.source h)) g)
      (x := (S.quiver.source g).map F.letter) (y := (S.quiver.target g).map F.letter)
      (by rw [hw]; exact F.map_mem _ _)
    have key := exchange_mem_ideal (R := R) (F.map_mem z h) hn
    convert key using 1 <;>
      simp [onDiagrams_slice, whisk_whisk, GradedTwoQuiver.pathWeight, S.quiver.weight_target h]

include hrel in
/-- Relations go to the ideal. -/
lemma onDiagrams_mem_ideal {a : S.quiver.DiagramAlgebra k} (ha : a ∈ S.relations lam x y) :
    F.onDiagrams lam a ∈
      ideal k act reg dom cod R (F.obj lam) (x.map F.letter) (y.map F.letter) := by
  induction ha using Submodule.span_induction with
  | zero => simp
  | add e e' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c e _ h => rw [map_smul]; exact Submodule.smul_mem _ c h
  | mem e he =>
    obtain ⟨u, v, s, t, r, p, q, hr, hp, hq, rfl⟩ := he
    rw [map_mul, map_mul, F.onDiagrams_whisker]
    have hm := F.onDiagrams_localRelation hrel hr
    rw [← F.wordAct_map] at hm
    have h1 := whisk_mem_ideal (u := u.map F.letter) (v := v.map F.letter) hm
    rw [← List.map_append, ← List.map_append, ← List.map_append, ← List.map_append] at h1
    exact mul_mem_ideal_of_mem_cells
      (mul_mem_ideal_of_mem_cells' (F.onDiagrams_mem_cells hp) h1) (F.onDiagrams_mem_cells hq)

/-- The map of diagrams given by the images of the generators. -/
def toDiagramMap : DiagramMap S act reg dom cod R where
  obj := F.obj
  letter := F.letter
  act_obj := F.act_obj
  hom := F.onDiagrams
  mem_cells _ _ _ _ := F.onDiagrams_mem_cells
  mem_ideal _ _ _ _ := F.onDiagrams_mem_ideal hrel
  hom_whisker := F.onDiagrams_whisker

section Graded

variable {S : TwoPresentation.{w} k L' X' ℤ} {F : GeneratorImage S act reg dom cod}
  {gdeg : G → ℤ}

/-- Degrees need only be respected by the images of the generators. -/
lemma respectsDegree
    (hrel : ∀ (z : X') (s t : List L') (r : S.quiver.DiagramAlgebra k), S.relation z s t r →
      F.onDiagrams z r ∈ ideal k act reg dom cod R (F.obj z) (s.map F.letter) (t.map F.letter))
    (hdeg : ∀ z g, F.map z g ∈ PreCell.homogeneousPart k gdeg (S.quiver.degree z g)) :
    (F.toDiagramMap hrel).RespectsDegree gdeg := by
  intro lam x y n a ha
  show F.onDiagrams lam a ∈ _
  rw [GradedTwoQuiver.homogeneousDiagrams, MonoidAlgebra.supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | zero => simp
  | add e e' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c e _ h => rw [map_smul]; exact Submodule.smul_mem _ c h
  | mem e he =>
    obtain ⟨p, ⟨_, hn⟩, rfl⟩ := he
    rw [← hn]
    suffices ∀ q : List S.quiver.Slice,
        F.onDiagrams lam (MonoidAlgebra.single (FreeMonoid.ofList q) 1) ∈
          PreCell.homogeneousPart k gdeg (GradedTwoQuiver.diagramDegree lam q) from
      this (FreeMonoid.toList p)
    intro q
    induction q with
    | nil => exact (map_one (F.onDiagrams lam)).symm ▸ one_mem_homogeneousPart
    | cons s q ih =>
      rw [single_cons, map_mul, onDiagrams_slice]
      exact mem_homogeneousPart_of_eq
        (mul_mem_homogeneousPart (whisk_mem_homogeneousPart _ _ (hdeg _ _)) ih)
        (by simp [GradedTwoQuiver.diagramDegree, Slice.degree])

end Graded

end GeneratorImage

end TwoPresentation

end Canon
