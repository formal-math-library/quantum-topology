/-
The labels after a change of the order of the vertices that moves some simplices.
-/
import Canon.Bridge.Proofs.DouglasReutter.Locality.Faces
import Canon.Lemmas.DouglasReutter.Reorder.DualObject

/-!
# Twisted representatives

A change of the order of the vertices keeps the order on the simplices that it does not move.
An edge that it moves has its object replaced by the dual, and a triangle that it moves has its
1-morphism replaced by the one of a twist: a bijection on isomorphism classes of simple
1-morphisms that keeps dimensions.  The images of the representatives of a complete choice form
a complete choice, and the labels correspond bijectively on edges and on triangles.

* `DouglasReutter.Locality.Twist`: twists.
* `DouglasReutter.Locality.Twist.Pattern`: the change of order and what it moves.
* `DouglasReutter.Locality.Twist.Pattern.choice`: the choice of the images.
* `DouglasReutter.Locality.Twist.Pattern.low`: the labels of edges and triangles.
-/

namespace DouglasReutter.Locality

open CategoryTheory Bicategory SemistrictMonoidal
open scoped Classical

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]

/-- The objects and the 1-morphism of a triangle label, with the palette forgotten. -/
def rawTri {ρ : Palette M} (l : TriLabel ρ) : Σ A X Y : B, M.tensorObj A X ⟶ Y :=
  ⟨l.1, l.2.1, l.2.2.1, l.2.2.2.1⟩

omit [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] in
/-- The data of a fitting 1-morphism at the increasing listing. -/
theorem FitsTri.mem {ω : Palette M} {V : Type*} [LinearOrder V] {R : Choice ω V} {x y z : V}
    (hxy : x < y) (hyz : y < z) {A X Y : B} {f : M.tensorObj A X ⟶ Y}
    (hf : FitsTri R {x, y, z} f) :
    A ∈ R.obj {x, y} ∧ X ∈ R.obj {y, z} ∧ Y ∈ R.obj {x, z} ∧ f ∈ R.hom {x, y, z} A X Y := by
  obtain ⟨x', y', z', hxy', hyz', e, hmem⟩ := hf
  obtain ⟨rfl, rfl, rfl⟩ := eq_of_triple_eq hxy hyz hxy' hyz' e
  exact hmem

/-- A twist of the 1-morphisms of triangles: a map to triangles between the objects `obj₁`,
`obj₂`, `obj₃`, each among the three old ones and their duals, that is a bijection on isomorphism
classes of simple 1-morphisms and keeps dimensions. -/
structure Twist (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P) where
  /-- The object of the first edge. -/
  obj₁ : B → B → B → B
  /-- The object of the second edge. -/
  obj₂ : B → B → B → B
  /-- The object of the long edge. -/
  obj₃ : B → B → B → B
  /-- The 1-morphism. -/
  map {A X Y : B} :
    (M.tensorObj A X ⟶ Y) → (M.tensorObj (obj₁ A X Y) (obj₂ A X Y) ⟶ obj₃ A X Y)
  obj_mem {A X Y : B} {E : Set B} : A ∈ E → X ∈ E → Y ∈ E →
    obj₁ A X Y ∈ E ∪ S.dualObj '' E ∧ obj₂ A X Y ∈ E ∪ S.dualObj '' E ∧
      obj₃ A X Y ∈ E ∪ S.dualObj '' E
  obj_inj {A X Y A' X' Y' : B} : obj₁ A X Y = obj₁ A' X' Y' → obj₂ A X Y = obj₂ A' X' Y' →
    obj₃ A X Y = obj₃ A' X' Y' → A = A' ∧ X = X' ∧ Y = Y'
  simple_map {A X Y : B} {f : M.tensorObj A X ⟶ Y} : Simple f → Simple (map f)
  exists_iso {A X Y : B} (g : M.tensorObj (obj₁ A X Y) (obj₂ A X Y) ⟶ obj₃ A X Y) :
    Simple g → ∃ f : M.tensorObj A X ⟶ Y, Simple f ∧ Nonempty (g ≅ map f)
  iso_iff {A X Y : B} {f g : M.tensorObj A X ⟶ Y} : Simple f → Simple g →
    (Nonempty (map f ≅ map g) ↔ Nonempty (f ≅ g))
  dim_map {A X Y : B} {f : M.tensorObj A X ⟶ Y} : Simple f → h.dim S (map f) = h.dim S f

variable {h : M.IsPrefusion k} {P : M.PlanarPivotal} {S : Pivotal P} (T : Twist h S)
  (ω : Palette M)

/-- The image of a triangle with a simple 1-morphism of the palette. -/
def Twist.image (t : TriLabel ω) : Σ A X Y : B, M.tensorObj A X ⟶ Y :=
  ⟨_, _, _, T.map t.2.2.2.1⟩

/-- The palette with the duals and with the twisted 1-morphisms. -/
def Twist.palette : Palette M where
  obj := ω.obj ∪ S.dualObj '' ω.obj
  hom A X Y := {g | A ∈ ω.obj ∪ S.dualObj '' ω.obj ∧ X ∈ ω.obj ∪ S.dualObj '' ω.obj ∧
    Y ∈ ω.obj ∪ S.dualObj '' ω.obj ∧ (g ∈ ω.hom A X Y ∨ ∃ t, T.image ω t = ⟨A, X, Y, g⟩)}
  finite_obj := ω.finite_obj.union (ω.finite_obj.image _)
  finite_hom A X Y := by
    have := finite_label (ω := ω) (k := k)
    have : Finite (TriLabel ω) := Finite.of_injective (fun t => (.inr (.inl t) : Label ω k))
      fun _ _ e => Sum.inl.inj (Sum.inr.inj e)
    refine ((ω.finite_hom A X Y).union
      ((Set.finite_range (T.image ω)).preimage (f := fun g => ⟨A, X, Y, g⟩) ?_)).subset
        fun g hg => ?_
    · exact Function.Injective.injOn fun _ _ e => by simpa using e
    · exact hg.2.2.2
  isSimple_of_mem := by
    rintro A (hA | ⟨A, hA, rfl⟩)
    exacts [ω.isSimple_of_mem hA, Reorder.isSimple_dualObj S h (ω.isSimple_of_mem hA)]
  simple_of_mem := by
    rintro A X Y g ⟨-, -, -, hg | ⟨⟨A', X', Y', f, hf⟩, he⟩⟩
    · exact ω.simple_of_mem hg
    · cases he
      exact T.simple_map (ω.simple_of_mem hf)
  mem_obj_of_mem_hom hg := ⟨hg.1, hg.2.1, hg.2.2.1⟩

/-- The palette of the twist contains the old one. -/
theorem Twist.le_palette : ω.Le (T.palette ω) :=
  ⟨Set.subset_union_left, fun _ _ _ _ hg => ⟨.inl (ω.mem_obj_of_mem_hom hg).1,
    .inl (ω.mem_obj_of_mem_hom hg).2.1, .inl (ω.mem_obj_of_mem_hom hg).2.2, .inl hg⟩⟩

/-- The twisted 1-morphism as one of the palette. -/
def Twist.mapHom {A X Y : B} (f : ω.hom A X Y) :
    (T.palette ω).hom (T.obj₁ A X Y) (T.obj₂ A X Y) (T.obj₃ A X Y) :=
  ⟨T.map f.1, by
    obtain ⟨hA, hX, hY⟩ := ω.mem_obj_of_mem_hom f.2
    obtain ⟨h₁, h₂, h₃⟩ := T.obj_mem hA hX hY
    exact ⟨h₁, h₂, h₃, .inr ⟨⟨A, X, Y, f⟩, rfl⟩⟩⟩

/-- The twisted label of a triangle. -/
def Twist.triLabel : TriLabel ω → TriLabel (T.palette ω)
  | ⟨_, _, _, f⟩ => ⟨_, _, _, T.mapHom ω f⟩

variable {V : Type*} [LinearOrder V]

/-- A change of order, the simplices that it moves, and the roles of the edges of a moved
triangle. -/
structure Twist.Pattern (V : Type*) [LinearOrder V] where
  /-- The change of order. -/
  perm : Equiv.Perm V
  /-- The moved simplices. -/
  moved : Finset V → Prop
  moved_mono {s t : Finset V} : s ⊆ t → moved s → moved t
  strictMonoOn {s : Finset V} : ¬moved s → StrictMonoOn perm s
  roles {x y z : V} : x < y → y < z → moved {x, y, z} → ∀ o : Finset V → B,
    ∃ x' y' z', x' < y' ∧ y' < z' ∧ ({x, y, z} : Finset V).image perm = {x', y', z'} ∧
      ∀ o' : Finset V → B,
        (∀ e : Finset V, e ⊆ {x, y, z} → e.card = 2 →
          o' (e.image perm) = if moved e then S.dualObj (o e) else o e) →
        T.obj₁ (o {x, y}) (o {y, z}) (o {x, z}) = o' {x', y'} ∧
        T.obj₂ (o {x, y}) (o {y, z}) (o {x, z}) = o' {y', z'} ∧
        T.obj₃ (o {x, y}) (o {y, z}) (o {x, z}) = o' {x', z'}

variable {T} (K : T.Pattern V) {ω} (R : Choice ω V)

namespace Twist.Pattern

/-- The simplex before the change. -/
theorem image_symm_image (s : Finset V) :
    (s.image K.perm).image K.perm.symm = s := by
  rw [Finset.image_image, Equiv.symm_comp_self, Finset.image_id]

/-- The simplex after the change. -/
theorem image_image_symm (t : Finset V) :
    (t.image K.perm.symm).image K.perm = t := by
  rw [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]

/-- The object that an edge gets. -/
noncomputable def edge (e : Finset V) (A : B) : B :=
  if K.moved e then S.dualObj A else A

/-- Twice the change of the object is the identity. -/
theorem edge_edge (e : Finset V) (A : B) : K.edge e (K.edge e A) = A := by
  unfold edge
  split_ifs
  exacts [S.dualObj_dualObj A, rfl]

/-- The object of a palette goes to one of the twisted palette. -/
theorem edge_mem (e : Finset V) {A : B} (hA : A ∈ ω.obj) :
    K.edge e A ∈ (T.palette ω).obj := by
  unfold edge
  split_ifs
  exacts [.inr ⟨A, hA, rfl⟩, .inl hA]

/-- The choice of the images of the representatives. -/
noncomputable def choice : Choice (T.palette ω) V where
  obj e := K.edge (e.image K.perm.symm) '' R.obj (e.image K.perm.symm)
  hom t A X Y :=
    if K.moved (t.image K.perm.symm) then
      {g | g ∈ (T.palette ω).hom A X Y ∧ ∃ l : TriLabel ω,
        FitsTri R (t.image K.perm.symm) l.2.2.2.1 ∧ T.image ω l = ⟨A, X, Y, g⟩}
    else R.hom (t.image K.perm.symm) A X Y
  obj_subset e := by
    rintro _ ⟨A, hA, rfl⟩
    exact K.edge_mem _ (R.obj_subset _ hA)
  hom_subset t A X Y := by
    split_ifs
    exacts [fun g hg => hg.1, (R.hom_subset _ A X Y).trans ((T.le_palette ω).hom A X Y)]

/-- The label that an edge or a triangle gets. -/
noncomputable def low (s : Finset V) : Label ω k → Label (T.palette ω) k
  | .inl a => .inl ⟨K.edge s a.1, K.edge_mem s a.2⟩
  | .inr (.inl t) =>
    if K.moved s then .inr (.inl (T.triLabel ω t))
    else Label.map k (T.le_palette ω) (.inr (.inl t))
  | .inr (.inr x) => Label.map k (T.le_palette ω) (.inr (.inr x))

variable {R}

/-- **The listing of a moved or unmoved triangle after the change**, with the objects of its
edges. -/
theorem exists_listing {x y z : V} (hxy : x < y) (hyz : y < z) {A X Y : B} {g : ω.hom A X Y}
    {o o' : Finset V → B}
    (ho' : ∀ e : Finset V, e ⊆ {x, y, z} → e.card = 2 → o' (e.image K.perm) = K.edge e (o e))
    (hA : A = o {x, y}) (hX : X = o {y, z}) (hY : Y = o {x, z}) :
    HasEdges o' (({x, y, z} : Finset V).image K.perm)
      (K.low {x, y, z} (.ofTri g : Label ω k)) := by
  subst hA hX hY
  by_cases hm : K.moved {x, y, z}
  · obtain ⟨x', y', z', hxy', hyz', him, hr⟩ := K.roles hxy hyz hm o
    obtain ⟨e₁, e₂, e₃⟩ := hr o' ho'
    refine ⟨x', y', z', hxy', hyz', him, ?_⟩
    rw [low, if_pos hm, ← e₁, ← e₂, ← e₃]
    exact ⟨T.mapHom ω g, rfl⟩
  · have hmono := K.strictMonoOn hm
    refine ⟨K.perm x, K.perm y, K.perm z, hmono (by simp) (by simp) hxy,
      hmono (by simp) (by simp) hyz, by simp, ?_⟩
    have he : ∀ p q, p ∈ ({x, y, z} : Finset V) → q ∈ ({x, y, z} : Finset V) → p ≠ q →
        o' {K.perm p, K.perm q} = o {p, q} := fun p q hp hq hpq => by
      have hsub : ({p, q} : Finset V) ⊆ {x, y, z} :=
        Finset.insert_subset_iff.2 ⟨hp, Finset.singleton_subset_iff.2 hq⟩
      have := ho' {p, q} hsub (Finset.card_pair hpq)
      rwa [edge, if_neg (mt (K.moved_mono hsub) hm), Finset.image_insert,
        Finset.image_singleton] at this
    rw [low, if_neg hm, he x y (by simp) (by simp) hxy.ne, he y z (by simp) (by simp) hyz.ne,
      he x z (by simp) (by simp) (hxy.trans hyz).ne]
    exact ⟨⟨g.1, (T.le_palette ω).hom _ _ _ g.2⟩, rfl⟩

/-- A fitting label of a triangle goes to one that fits. -/
theorem fitsTri_low {t : Finset V} {A X Y : B} {g : ω.hom A X Y} (hg : FitsTri R t g.1) :
    Fits (K.choice R) (t.image K.perm) (K.low t (.ofTri g : Label ω k)) := by
  obtain ⟨x, y, z, hxy, hyz, rfl, hA, hX, hY, hgR⟩ := id hg
  have hne : ({x, y} : Finset V) ≠ {y, z} ∧ ({x, y} : Finset V) ≠ {x, z} ∧
      ({y, z} : Finset V) ≠ {x, z} := by
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · have : x ∈ ({y, z} : Finset V) := e ▸ Finset.mem_insert_self x {y}
      simp [hxy.ne, (hxy.trans hyz).ne] at this
    · have : y ∈ ({x, z} : Finset V) := e ▸ (by simp)
      simp [hxy.ne', hyz.ne] at this
    · have : x ∈ ({y, z} : Finset V) := e.symm ▸ Finset.mem_insert_self x {z}
      simp [hxy.ne, (hxy.trans hyz).ne] at this
  let o : Finset V → B := fun e => if e = {x, y} then A else if e = {y, z} then X else Y
  have ho : ∀ e : Finset V, e ⊆ {x, y, z} → e.card = 2 → o e ∈ R.obj e := by
    intro e he h2
    obtain e | e | e := eq_edge_of_subset hxy hyz he h2
    all_goals simp [o, e, hne.2.1.symm, hne.2.2.symm, hne.1.symm, hA, hX, hY]
  obtain ⟨x', y', z', hxy', hyz', him, g', hg'⟩ := K.exists_listing hxy hyz
    (g := g) (o := o) (o' := fun e => K.edge (e.image K.perm.symm) (o (e.image K.perm.symm)))
    (fun e _ _ => by rw [K.image_symm_image]) (by simp [o]) (by simp [o, hne.1.symm])
    (by simp [o, hne.2.1.symm, hne.2.2.symm])
  have hmem : ∀ p q, p ∈ ({x', y', z'} : Finset V) → q ∈ ({x', y', z'} : Finset V) → p ≠ q →
      K.edge (({p, q} : Finset V).image K.perm.symm) (o (({p, q} : Finset V).image K.perm.symm)) ∈
        (K.choice R).obj {p, q} := fun p q hp hq hpq => by
    refine ⟨_, ho _ ?_ ?_, rfl⟩
    · rw [← K.image_symm_image {x, y, z}, him]
      exact Finset.image_subset_image
        (Finset.insert_subset_iff.2 ⟨hp, Finset.singleton_subset_iff.2 hq⟩)
    · rw [Finset.card_image_of_injective _ K.perm.symm.injective, Finset.card_pair hpq]
  rw [hg']
  refine ⟨x', y', z', hxy', hyz', him, hmem x' y' (by simp) (by simp) hxy'.ne,
    hmem y' z' (by simp) (by simp) hyz'.ne, hmem x' z' (by simp) (by simp) (hxy'.trans hyz').ne,
    ?_⟩
  change g'.1 ∈ ite _ _ _
  rw [K.image_symm_image]
  by_cases hm : K.moved {x, y, z}
  · rw [if_pos hm]
    rw [low, if_pos hm] at hg'
    exact ⟨g'.2, ⟨A, X, Y, g⟩, hg, congrArg rawTri (Sum.inl.inj (Sum.inr.inj hg'))⟩
  · rw [if_neg hm]
    rw [low, if_neg hm] at hg'
    have : ∀ p q : Σ A X Y : B, M.tensorObj A X ⟶ Y, p = q →
        p.2.2.2 ∈ R.hom {x, y, z} p.1 p.2.1 p.2.2.1 →
          q.2.2.2 ∈ R.hom {x, y, z} q.1 q.2.1 q.2.2.1 := by
      rintro p _ rfl
      exact id
    exact this _ _ (congrArg rawTri (Sum.inl.inj (Sum.inr.inj hg'))) hgR

/-- **The images of complete representatives are complete.** -/
theorem isComplete_choice (hR : R.IsComplete)
    :
    (K.choice R).IsComplete := by
  refine ⟨fun e he A hA => ?_, fun x' y' z' hxy' hyz' A hA X hX Y hY f hf => ?_⟩
  · have hc : (e.image K.perm.symm).card = 2 := by
      rw [Finset.card_image_of_injective _ K.perm.symm.injective, he]
    have hsimple : IsSimple (K.edge (e.image K.perm.symm) A) := by
      unfold edge
      split_ifs
      exacts [Reorder.isSimple_dualObj S h hA, hA]
    have hmap : ∀ U W : B, Nonempty (Bicategory.Equivalence U W) →
        Nonempty (Bicategory.Equivalence (K.edge (e.image K.perm.symm) U)
          (K.edge (e.image K.perm.symm) W)) := by
      intro U W hUW
      unfold edge
      split_ifs
      exacts [Reorder.nonempty_equivalence_dualObj S hUW, hUW]
    obtain ⟨X, ⟨hX, hXA⟩, huniq⟩ := hR.1 _ hc _ hsimple
    refine ⟨_, ⟨⟨X, hX, rfl⟩, by simpa [K.edge_edge] using hmap _ _ hXA⟩, ?_⟩
    rintro _ ⟨⟨W, hW, rfl⟩, hWA⟩
    rw [huniq W ⟨hW, by simpa [K.edge_edge] using hmap _ _ hWA⟩]
  set s := ({x', y', z'} : Finset V).image K.perm.symm with hs
  show ∃! g, g ∈ ite _ _ _ ∧ _
  rw [← hs]
  by_cases hm : K.moved s
  · rw [if_pos hm]
    obtain ⟨x, y, z, hxy, hyz, hsxyz⟩ := exists_lt_lt_eq (s := s) (by
      rw [hs, Finset.card_image_of_injective _ K.perm.symm.injective]
      exact Finset.card_eq_three.2 ⟨x', y', z', hxy'.ne, (hxy'.trans hyz').ne, hyz'.ne, rfl⟩)
    have him : ({x, y, z} : Finset V).image K.perm = {x', y', z'} := by
      rw [← hsxyz, hs, K.image_image_symm]
    let o' : Finset V → B := fun e => if e = {x', y'} then A else if e = {y', z'} then X else Y
    have hne : ({x', z'} : Finset V) ≠ {x', y'} ∧ ({x', z'} : Finset V) ≠ {y', z'} ∧
        ({y', z'} : Finset V) ≠ {x', y'} := by
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
      · have : z' ∈ ({x', y'} : Finset V) := e ▸ by simp
        simp [hyz'.ne', (hxy'.trans hyz').ne'] at this
      · have : x' ∈ ({y', z'} : Finset V) := e ▸ Finset.mem_insert_self x' {z'}
        simp [hxy'.ne, (hxy'.trans hyz').ne] at this
      · have : z' ∈ ({x', y'} : Finset V) := e ▸ by simp
        simp [hyz'.ne', (hxy'.trans hyz').ne'] at this
    let o : Finset V → B := fun e => K.edge e (o' (e.image K.perm))
    obtain ⟨x'', y'', z'', hxy'', hyz'', him', hr⟩ := K.roles hxy hyz (hsxyz ▸ hm) o
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_triple_eq hxy' hyz' hxy'' hyz'' (him.symm.trans him')
    obtain ⟨e₁, e₂, e₃⟩ := hr o' fun e _ _ => (K.edge_edge e _).symm
    have hmem : ∀ p q, p ∈ ({x, y, z} : Finset V) → q ∈ ({x, y, z} : Finset V) → p ≠ q →
        o {p, q} ∈ R.obj {p, q} := by
      intro p q hp hq hpq
      obtain e | e | e := eq_edge_of_subset hxy' hyz' (e := ({p, q} : Finset V).image K.perm)
        (him ▸ Finset.image_subset_image
          (Finset.insert_subset_iff.2 ⟨hp, Finset.singleton_subset_iff.2 hq⟩))
        (by rw [Finset.card_image_of_injective _ K.perm.injective, Finset.card_pair hpq])
      all_goals
        have hpre : ({p, q} : Finset V) =
            (({p, q} : Finset V).image K.perm).image K.perm.symm := (K.image_symm_image _).symm
        rw [e] at hpre
      · obtain ⟨W, hW, hWA⟩ := hA
        rw [← hpre] at hW hWA
        simpa [o, o', e, ← hWA, K.edge_edge] using hW
      · obtain ⟨W, hW, hWA⟩ := hX
        rw [← hpre] at hW hWA
        simpa [o, o', e, hne.2.2, ← hWA, K.edge_edge] using hW
      · obtain ⟨W, hW, hWA⟩ := hY
        rw [← hpre] at hW hWA
        simpa [o, o', e, hne.1, hne.2.1, ← hWA, K.edge_edge] using hW
    have ha := hmem x y (by simp) (by simp) hxy.ne
    have hb := hmem y z (by simp) (by simp) hyz.ne
    have hc := hmem x z (by simp) (by simp) (hxy.trans hyz).ne
    simp only [o', if_true, hne.1, hne.2.1, hne.2.2, if_false] at e₁ e₂ e₃
    rw [hsxyz]
    clear_value o
    generalize o {x, y} = a at ha e₁ e₂ e₃
    generalize o {y, z} = b at hb e₁ e₂ e₃
    generalize o {x, z} = c at hc e₁ e₂ e₃
    subst e₁ e₂ e₃
    obtain ⟨f₀, hf₀, ⟨i⟩⟩ := T.exists_iso f hf
    obtain ⟨g₀, ⟨hg₀, hi⟩, huniq⟩ := hR.2 x y z hxy hyz a ha b hb c hc f₀ hf₀
    have hg₀s : Simple g₀ := ω.simple_of_mem (R.hom_subset _ _ _ _ hg₀)
    obtain ⟨j⟩ := (T.iso_iff hf₀ hg₀s).2 hi
    refine ⟨T.map g₀, ⟨⟨(T.mapHom ω ⟨g₀, R.hom_subset _ _ _ _ hg₀⟩).2,
      ⟨a, b, c, g₀, R.hom_subset _ _ _ _ hg₀⟩, ⟨x, y, z, hxy, hyz, rfl, ha, hb, hc, hg₀⟩, rfl⟩,
      ⟨i ≪≫ j⟩⟩, ?_⟩
    rintro g ⟨⟨-, ⟨a₁, b₁, c₁, g₁⟩, hfit, he⟩, ⟨i₁⟩⟩
    simp only [Twist.image] at he
    obtain ⟨rfl, rfl, rfl⟩ := T.obj_inj (congrArg (·.1) he) (congrArg (·.2.1) he)
      (congrArg (·.2.2.1) he)
    obtain rfl : T.map g₁.1 = g := by simpa using he
    obtain ⟨-, -, -, hg₁⟩ := hfit.mem hxy hyz
    rw [← huniq g₁.1 ⟨hg₁, (T.iso_iff hf₀ (ω.simple_of_mem g₁.2)).1 ⟨i.symm ≪≫ i₁⟩⟩]
  · rw [if_neg hm]
    have hp : ∀ v ∈ ({x', y', z'} : Finset V), K.perm.symm v ∈ s :=
      fun v hv => Finset.mem_image_of_mem _ hv
    have hlt : ∀ p q, p ∈ ({x', y', z'} : Finset V) → q ∈ ({x', y', z'} : Finset V) → p < q →
        K.perm.symm p < K.perm.symm q := fun p q hp' hq' hpq =>
      ((K.strictMonoOn hm).lt_iff_lt (hp p hp') (hp q hq')).1 (by simpa using hpq)
    have hobj : ∀ p q, p ∈ ({x', y', z'} : Finset V) → q ∈ ({x', y', z'} : Finset V) →
        ∀ W ∈ (K.choice R).obj {p, q}, W ∈ R.obj {K.perm.symm p, K.perm.symm q} := by
      rintro p q hp' hq' _ ⟨W, hW, rfl⟩
      rw [edge, if_neg (mt (K.moved_mono (Finset.image_subset_image
        (Finset.insert_subset_iff.2 ⟨hp', Finset.singleton_subset_iff.2 hq'⟩))) hm)]
      simpa using hW
    have hs' : s = {K.perm.symm x', K.perm.symm y', K.perm.symm z'} := by simp [hs]
    rw [hs']
    exact hR.2 _ _ _ (hlt x' y' (by simp) (by simp) hxy') (hlt y' z' (by simp) (by simp) hyz') A
      (hobj x' y' (by simp) (by simp) A hA) X (hobj y' z' (by simp) (by simp) X hX) Y
      (hobj x' z' (by simp) (by simp) Y hY) f hf

end Twist.Pattern

end DouglasReutter.Locality
