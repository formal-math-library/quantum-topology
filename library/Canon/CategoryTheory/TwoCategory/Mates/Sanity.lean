import Canon.Lemmas.ComplementaryLemmas.Pasting.Examples
import Canon.Lemmas.ComplementaryLemmas.Pasting.Faces

/-!
# Tests for well-formed pasting diagrams

Tests for `CategoryTheory.Bicategory.PastingDiagram.WellFormed`.

* **The pasting theorem**: the composite of a well-formed diagram does not depend on the order in
  which the 2-cells are applied (`composite_eq_of_wellFormed`, `existsUnique_composite`).
* No bounded face is left without a 2-cell: Euler's formula (`card_add_eq_of_wellFormed`).
* A diagram is well-formed exactly if it is built from its source 1-cell by gluing on the 2-cells
  one after the other (`wellFormed_iff`).
* Examples: the diagram with six 2-cells of the source (`wellFormed_sixCells`); two 2-cells side by
  side, which paste to their horizontal composite (`wellFormed_sideBySide`).
* Not well-formed: a 2-cell on a point (`not_wellFormed_onPoint`), and a 1-cell across a face that
  has no 2-cell (`not_wellFormed_chord`).
-/

namespace ComplementaryLemmas.Pasting

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {D : PastingDiagram B}

/-- The ends of a well-formed diagram, and its source and target 1-cells. -/
theorem exists_ends (h : D.WellFormed) :
    ∃ (a z : D.V) (src tgt : Quiver.Path a z),
      (∀ v, (∀ x : D.V, IsEmpty (x ⟶ v)) ↔ v = a) ∧ (∀ v, (∀ x : D.V, IsEmpty (v ⟶ x)) ↔ v = z) ∧
      (∀ i, ∀ e ∈ D.edges src, e ∉ D.edges (D.cod i)) ∧
      (∀ i, ∀ e ∈ D.edges tgt, e ∉ D.edges (D.dom i)) ∧
      (∃ l, l.Perm (List.finRange D.n) ∧ Nonempty (D.Sweep src tgt l)) ∧
      ∀ p : Quiver.Path a z,
        ∃ l₁ l₂, Nonempty (D.Sweep src p l₁) ∧ Nonempty (D.Sweep p tgt l₂) := by
  obtain ⟨a, z, src, tgt, ha, hz, hsrc, htgt, hp⟩ := h.exists_sweep
  refine ⟨a, z, src, tgt, fun v => ⟨fun hv => h.existsUnique_source.unique hv ha, ?_⟩,
    fun v => ⟨fun hv => h.existsUnique_target.unique hv hz, ?_⟩, (hsrc src).2 rfl, (htgt tgt).2 rfl,
    ?_, fun p => ?_⟩
  · rintro rfl
    exact ha
  · rintro rfl
    exact hz
  · obtain ⟨l, l', hl, ⟨S⟩, ⟨S'⟩⟩ := hp src
    exact ⟨l ++ l', hl, nonempty_append S S'⟩
  · obtain ⟨l, l', -, S, S'⟩ := hp p
    exact ⟨l, l', S, S'⟩

/-- **The pasting theorem**: in a well-formed diagram two sequences of steps between the same two
paths have the same composite. -/
theorem composite_eq_of_wellFormed (h : D.WellFormed) {x y : D.V} {p q : Quiver.Path x y}
    {l l' : List (Fin D.n)} (S : D.Sweep p q l) (S' : D.Sweep p q l') :
    S.composite = S'.composite := by
  obtain ⟨a, z, src, tgt, -, -, hsrc, -, ⟨L, hL, ⟨S₀⟩⟩, -⟩ := exists_ends h
  exact composite_eq h.acyclic h.dom_pos h.cod_unique hsrc S₀ hL S S'

/-- A well-formed diagram has exactly one composite, a 2-cell from its source 1-cell to its target
1-cell. -/
theorem existsUnique_composite (h : D.WellFormed) :
    ∃ (a z : D.V) (src tgt : Quiver.Path a z),
      (∀ i, ∀ e ∈ D.edges src, e ∉ D.edges (D.cod i)) ∧
      (∀ i, ∀ e ∈ D.edges tgt, e ∉ D.edges (D.dom i)) ∧
      ∃! γ : D.pathComp src ⟶ D.pathComp tgt,
        ∃ (l : List (Fin D.n)) (S : D.Sweep src tgt l), S.composite = γ := by
  obtain ⟨a, z, src, tgt, -, -, hsrc, htgt, ⟨l, -, ⟨S⟩⟩, -⟩ := exists_ends h
  refine ⟨a, z, src, tgt, hsrc, htgt, S.composite, ⟨l, S, rfl⟩, ?_⟩
  rintro _ ⟨l', S', rfl⟩
  exact composite_eq_of_wellFormed h S' S

/-- **Euler's formula**: a well-formed diagram with `V` objects and `E` 1-cells has `E - V + 1`
2-cells, one for each bounded face. -/
theorem card_add_eq_of_wellFormed (h : D.WellFormed) :
    Nat.card D.V + D.n = Nat.card (Σ u v : D.V, u ⟶ v) + 1 := by
  obtain ⟨a, z, src, tgt, ha, hz, hsrc, -, ⟨l, hl, ⟨S⟩⟩, hp⟩ := exists_ends h
  have hav := nonempty_path_of_source h.acyclic fun b hb => (ha b).1 hb
  have hzv := nonempty_path_of_sink h.acyclic fun b hb => (hz b).1 hb
  exact card_add_eq h.acyclic h.dom_pos h.cod_unique hsrc S hl
    (mem_or_exists_of_through (fun p => (hp p).imp fun _ ⟨_, h, _⟩ => h) hav hzv)
    (inner_new_of_through h.acyclic h.dom_pos h.cod_unique hsrc S hl hp hav hzv) ha

open scoped Classical in
/-- Before and after a sequence that applies each 2-cell once, an edge is used once at most. -/
theorem count_add_le (hac : ∀ (x : D.V) (p : Quiver.Path x x), p.length = 0)
    (hcod : ∀ i j, ∀ e ∈ D.edges (D.cod i), e ∈ D.edges (D.cod j) → i = j) {a z : D.V}
    {src : Quiver.Path a z} (hsrc : ∀ i, ∀ e ∈ D.edges src, e ∉ D.edges (D.cod i)) (e) :
    (D.edges src).count e + ∑ i, (D.edges (D.cod i)).count e ≤ 1 := by
  by_cases he : e ∈ D.edges src
  · rw [Finset.sum_eq_zero fun k _ => List.count_eq_zero.2 (hsrc k e he), Nat.add_zero]
    exact List.nodup_iff_count_le_one.1 (nodup_edges hac src) e
  · rw [List.count_eq_zero.2 he, Nat.zero_add]
    by_cases hk : ∃ k, e ∈ D.edges (D.cod k)
    · obtain ⟨k, hk⟩ := hk
      rw [Finset.sum_eq_single k
        (fun m _ hm => List.count_eq_zero.2 fun h' => hm (hcod m k e h' hk)) (by simp)]
      exact List.nodup_iff_count_le_one.1 (nodup_edges hac (D.cod k)) e
    · push Not at hk
      rw [Finset.sum_eq_zero fun k _ => List.count_eq_zero.2 (hk k)]
      exact Nat.zero_le _

/-- A diagram is well-formed exactly if it is plane: it is built from its source path by gluing on
the 2-cells one after the other, each along its source, so that the edges and the inner vertices of
its target are new. -/
theorem wellFormed_iff :
    D.WellFormed ↔ ∃ (a z : D.V) (src tgt : Quiver.Path a z) (l : List (Fin D.n)),
      (∀ v, (∀ x : D.V, IsEmpty (x ⟶ v)) ↔ v = a) ∧ (∀ v, (∀ x : D.V, IsEmpty (v ⟶ x)) ↔ v = z) ∧
      (∀ (x : D.V) (p : Quiver.Path x x), p.length = 0) ∧ (∀ i, 0 < (D.dom i).length) ∧
      l.Perm (List.finRange D.n) ∧ Nonempty (D.Sweep src tgt l) ∧
      (∀ e, e ∈ D.edges src ∨ ∃ i, e ∈ D.edges (D.cod i)) ∧
      (∀ i, ∀ e ∈ D.edges (D.cod i), e ∉ D.edges src ∧ ∀ j, e ∈ D.edges (D.cod j) → i = j) ∧
      ∀ i v, Inner (D.cod i) v → v ∉ src.vertices ∧ ∀ j, Inner (D.cod j) v → i = j := by
  classical
  constructor
  · intro h
    obtain ⟨a, z, src, tgt, ha, hz, hsrc, -, ⟨l, hl, ⟨S⟩⟩, hp⟩ := exists_ends h
    have hav := nonempty_path_of_source h.acyclic fun b hb => (ha b).1 hb
    have hzv := nonempty_path_of_sink h.acyclic fun b hb => (hz b).1 hb
    exact ⟨a, z, src, tgt, l, ha, hz, h.acyclic, h.dom_pos, hl, ⟨S⟩,
      mem_or_exists_of_through (fun p => (hp p).imp fun _ ⟨_, h, _⟩ => h) hav hzv,
      fun i e he => ⟨fun he' => hsrc i e he' he, fun j hj => h.cod_unique i j e he hj⟩,
      inner_new_of_through h.acyclic h.dom_pos h.cod_unique hsrc S hl hp hav hzv⟩
  · rintro ⟨a, z, src, tgt, l, ha, hz, hac, hpos, hl, ⟨S⟩, hcover, hcod, hnew⟩
    have hsrc : ∀ i, ∀ e ∈ D.edges src, e ∉ D.edges (D.cod i) := fun i e he he' =>
      (hcod i e he').1 he
    have hcod' : ∀ i j, ∀ e ∈ D.edges (D.cod i), e ∈ D.edges (D.cod j) → i = j :=
      fun i j e he => (hcod i e he).2 j
    have hcount : ∀ e, (D.edges tgt).count e + ∑ i, (D.edges (D.dom i)).count e =
        (D.edges src).count e + ∑ i, (D.edges (D.cod i)).count e := fun e => by
      have h := count_edges S e
      rwa [(hl.map _).sum_eq, (hl.map _).sum_eq, ← Fin.sum_univ_def, ← Fin.sum_univ_def] at h
    have key : ∀ {s p : Quiver.Path a z}, (∀ e ∈ D.edges p, e ∈ D.edges s) → p = s := by
      intro s p hp
      obtain ⟨r, hr⟩ := exists_comp_of_edges hac p hp
      rw [hr, r.eq_nil_of_length_zero (hac _ r), Quiver.Path.comp_nil]
    refine ⟨⟨a, (ha a).2 rfl, fun b hb => (ha b).1 hb⟩, ⟨z, (hz z).2 rfl, fun b hb => (hz b).1 hb⟩,
      ⟨a, z, src, tgt, (ha a).2 rfl, (hz z).2 rfl, fun p => ⟨fun hp => key fun e he => ?_, ?_⟩,
      fun p => ⟨fun hp => key fun e he => ?_, ?_⟩,
      exists_sweep_through hac hpos hcod' S hl hcover hnew⟩, hac, hpos, hcod'⟩
    · exact (hcover e).resolve_right fun ⟨i, hi⟩ => hp i e he hi
    · rintro rfl
      exact hsrc
    · have h := hcount e
      rw [Finset.sum_eq_zero fun i _ => List.count_eq_zero.2 (hp i e he), Nat.add_zero] at h
      rw [← List.count_pos_iff, h]
      rcases hcover e with he | ⟨i, hi⟩
      · exact Nat.add_pos_left (List.count_pos_iff.2 he) _
      · exact Nat.add_pos_right _ (Finset.sum_pos' (fun _ _ => Nat.zero_le _)
          ⟨i, Finset.mem_univ i, List.count_pos_iff.2 hi⟩)
    · rintro rfl i e he he'
      have h := count_add_le hac hcod' hsrc e
      rw [← hcount e] at h
      have h₁ := List.count_pos_iff.2 he
      have h₂ : 0 < ∑ i, (D.edges (D.dom i)).count e := Finset.sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨i, Finset.mem_univ i, List.count_pos_iff.2 he'⟩
      omega

section SideBySide

variable {x y z : B} {f f' : x ⟶ y} {g g' : y ⟶ z} (α : f ⟶ f') (β : g ⟶ g')

/-- Two 2-cells side by side form a well-formed diagram. -/
theorem wellFormed_sideBySide : (sideBySide α β).WellFormed := by
  refine wellFormed_iff.2 ⟨.a, .z, source, target, _, ?_, ?_, vertex_length_eq_zero,
    dom_pos_sideBySide α β, .refl _, ⟨leftFirst α β⟩, mem_or_exists_sideBySide α β,
    fun i e he => ⟨fun he' => notMem_cod_sideBySide α β i e he' he,
      fun j => cod_unique_sideBySide α β i j e he⟩,
    fun i v hv => absurd hv (not_inner_sideBySide α β i v)⟩
  · rintro (_ | _ | _)
    · exact ⟨fun _ => rfl, fun _ x => ⟨by rintro (_ | _)⟩⟩
    · exact ⟨fun h => ((h .a).false Edge.f).elim, by rintro ⟨⟩⟩
    · exact ⟨fun h => ((h .m).false Edge.g).elim, by rintro ⟨⟩⟩
  · rintro (_ | _ | _)
    · exact ⟨fun h => ((h .m).false Edge.f).elim, by rintro ⟨⟩⟩
    · exact ⟨fun h => ((h .z).false Edge.g).elim, by rintro ⟨⟩⟩
    · exact ⟨fun _ => rfl, fun _ x => ⟨by rintro (_ | _)⟩⟩

/-- A step that applies a 2-cell at the start of a 1-cell. -/
theorem toHom_eq_whiskerRight {g₁ : y ⟶ z} {u : x ⟶ x} {s t : x ⟶ y} {p q : x ⟶ z} (hu : u = 𝟙 x)
    (hs : s = f) (ht : f' = t) (hg : g₁ = g) (hp : u ≫ s ≫ g₁ = p) (hq : u ≫ t ≫ g₁ = q)
    (hp' : p = f ≫ g) (hq' : f' ≫ g = q) :
    PastingStep.toHom ⟨x, y, u, s, t, eqToHom hs ≫ α ≫ eqToHom ht, g₁, hp, hq⟩ =
      eqToHom hp' ≫ α ▷ g ≫ eqToHom hq' := by
  subst hu hs ht hg hp hq'
  simp [PastingStep.toHom, Strict.leftUnitor_eqToIso]

/-- A step that applies a 2-cell at the end of a 1-cell. -/
theorem toHom_eq_whiskerLeft {f₁ : x ⟶ y} {u : z ⟶ z} {s t : y ⟶ z} {p q : x ⟶ z} (hu : u = 𝟙 z)
    (hs : s = g) (ht : g' = t) (hf : f₁ = f) (hp : f₁ ≫ s ≫ u = p) (hq : f₁ ≫ t ≫ u = q)
    (hp' : p = f ≫ g) (hq' : f ≫ g' = q) :
    PastingStep.toHom ⟨y, z, f₁, s, t, eqToHom hs ≫ β ≫ eqToHom ht, u, hp, hq⟩ =
      eqToHom hp' ≫ f ◁ β ≫ eqToHom hq' := by
  subst hu hs ht hf hp hq'
  simp [PastingStep.toHom, Strict.rightUnitor_eqToIso, whiskerLeft_eqToHom]

/-- Two 2-cells side by side paste to their horizontal composite. -/
theorem composite_sideBySide {l : List (Fin 2)} (S : (sideBySide α β).Sweep source target l) :
    S.composite = eqToHom (congrArg (· ≫ g) (Category.id_comp f)) ≫ α ▷ g ≫ f' ◁ β ≫
      eqToHom (congrArg (· ≫ g') (Category.id_comp f')).symm := by
  have h₁ : ((sideBySide α β).step (0 : Fin 2) .nil
      (Quiver.Hom.toPath (V := Vertex) Edge.g)).toHom =
      eqToHom (congrArg (· ≫ g) (Category.id_comp f)) ≫ α ▷ g ≫
        eqToHom (congrArg (· ≫ g) (Category.id_comp f')).symm :=
    toHom_eq_whiskerRight α rfl _ _ (Category.id_comp g) _ _ _ _
  have h₂ : ((sideBySide α β).step (1 : Fin 2) (Quiver.Hom.toPath (V := Vertex) Edge.f')
      .nil).toHom =
      eqToHom (congrArg (· ≫ g) (Category.id_comp f')) ≫ f' ◁ β ≫
        eqToHom (congrArg (· ≫ g') (Category.id_comp f')).symm :=
    toHom_eq_whiskerLeft β rfl _ _ (Category.id_comp f') _ _ _ _
  rw [composite_eq_of_wellFormed (wellFormed_sideBySide α β) S (leftFirst α β)]
  have h₃ : (eqToHom (congrArg (· ≫ g) (Category.id_comp f)) ≫ α ▷ g ≫
        eqToHom (congrArg (· ≫ g) (Category.id_comp f')).symm) ≫
      (eqToHom (congrArg (· ≫ g) (Category.id_comp f')) ≫ f' ◁ β ≫
        eqToHom (congrArg (· ≫ g') (Category.id_comp f')).symm) ≫ 𝟙 ((𝟙 x ≫ f') ≫ g') =
      eqToHom (congrArg (· ≫ g) (Category.id_comp f)) ≫ α ▷ g ≫ f' ◁ β ≫
        eqToHom (congrArg (· ≫ g') (Category.id_comp f')).symm := by simp
  exact (congrArg₂ (· ≫ ·) h₁ (congrArg (· ≫ 𝟙 _) h₂)).trans h₃

end SideBySide

section SixCells

/-- The objects of the diagram (B.1.4). -/
inductive SixObj
  | a | b | c | d | e | w | x | y | z
  deriving DecidableEq

instance : Fintype SixObj :=
  ⟨{.a, .b, .c, .d, .e, .w, .x, .y, .z}, by rintro (_ | _) <;> decide⟩

/-- The 1-cells of the diagram (B.1.4), with the letters that they have there. -/
inductive SixArr : SixObj → SixObj → Type
  | f : SixArr .a .b
  | g : SixArr .b .w
  | h : SixArr .w .z
  | i : SixArr .b .c
  | j : SixArr .c .e
  | k : SixArr .e .w
  | l : SixArr .w .y
  | m : SixArr .y .z
  | n : SixArr .a .c
  | p : SixArr .a .d
  | q : SixArr .d .e
  | r : SixArr .d .x
  | s : SixArr .x .y
  | t : SixArr .x .z

instance : Quiver SixObj := ⟨SixArr⟩

/-- The number of a 1-cell. -/
def sixNumber : (Σ u v : SixObj, u ⟶ v) → Fin 14
  | ⟨_, _, .f⟩ => 0
  | ⟨_, _, .g⟩ => 1
  | ⟨_, _, .h⟩ => 2
  | ⟨_, _, .i⟩ => 3
  | ⟨_, _, .j⟩ => 4
  | ⟨_, _, .k⟩ => 5
  | ⟨_, _, .l⟩ => 6
  | ⟨_, _, .m⟩ => 7
  | ⟨_, _, .n⟩ => 8
  | ⟨_, _, .p⟩ => 9
  | ⟨_, _, .q⟩ => 10
  | ⟨_, _, .r⟩ => 11
  | ⟨_, _, .s⟩ => 12
  | ⟨_, _, .t⟩ => 13

/-- Different 1-cells have different numbers. -/
theorem sixNumber_injective : Function.Injective sixNumber := by
  refine Function.LeftInverse.injective (g := ![⟨_, _, SixArr.f⟩, ⟨_, _, SixArr.g⟩,
    ⟨_, _, SixArr.h⟩, ⟨_, _, SixArr.i⟩, ⟨_, _, SixArr.j⟩, ⟨_, _, SixArr.k⟩, ⟨_, _, SixArr.l⟩,
    ⟨_, _, SixArr.m⟩, ⟨_, _, SixArr.n⟩, ⟨_, _, SixArr.p⟩, ⟨_, _, SixArr.q⟩, ⟨_, _, SixArr.r⟩,
    ⟨_, _, SixArr.s⟩, ⟨_, _, SixArr.t⟩]) ?_
  rintro ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl

instance (u v : SixObj) : Finite (u ⟶ v) :=
  Finite.of_injective (fun e => sixNumber ⟨u, v, e⟩) fun e e' h => by
    simpa using sixNumber_injective h

/-- The sources of the 2-cells `α`, `β`, `γ`, `δ`, `ε` and `ζ`. -/
def sixDom : (i : Fin 6) →
    Quiver.Path (![.b, .w, .a, .a, .d, .x] i : SixObj) (![.w, .z, .c, .e, .y, .z] i)
  | 0 => .cons .nil SixArr.g
  | 1 => .cons .nil SixArr.h
  | 2 => .cons (.cons .nil SixArr.f) SixArr.i
  | 3 => .cons (.cons .nil SixArr.n) SixArr.j
  | 4 => .cons (.cons (.cons .nil SixArr.q) SixArr.k) SixArr.l
  | 5 => .cons (.cons .nil SixArr.s) SixArr.m

/-- The targets of the 2-cells `α`, `β`, `γ`, `δ`, `ε` and `ζ`. -/
def sixCod : (i : Fin 6) →
    Quiver.Path (![.b, .w, .a, .a, .d, .x] i : SixObj) (![.w, .z, .c, .e, .y, .z] i)
  | 0 => .cons (.cons (.cons .nil SixArr.i) SixArr.j) SixArr.k
  | 1 => .cons (.cons .nil SixArr.l) SixArr.m
  | 2 => .cons .nil SixArr.n
  | 3 => .cons (.cons .nil SixArr.p) SixArr.q
  | 4 => .cons (.cons .nil SixArr.r) SixArr.s
  | 5 => .cons .nil SixArr.t

variable (L : SixObj ⥤q B)
  (γ : (i : Fin 6) → (composePath (L.mapPath (sixDom i)) ⟶ composePath (L.mapPath (sixCod i))))

/-- The diagram (B.1.4), with any objects, 1-cells and 2-cells. -/
def sixCells : PastingDiagram B where
  V := SixObj
  label := L
  n := 6
  cellSrc := ![.b, .w, .a, .a, .d, .x]
  cellTgt := ![.w, .z, .c, .e, .y, .z]
  dom := sixDom
  cod := sixCod
  cell := γ

/-- Its source 1-cell `f`, `g`, `h`. -/
abbrev sixSource : Quiver.Path SixObj.a SixObj.z :=
  .cons (.cons (.cons .nil SixArr.f) SixArr.g) SixArr.h

/-- Its target 1-cell `p`, `r`, `t`. -/
abbrev sixTarget : Quiver.Path SixObj.a SixObj.z :=
  .cons (.cons (.cons .nil SixArr.p) SixArr.r) SixArr.t

/-- The 2-cells in the order `α`, `β`, `γ`, `δ`, `ε`, `ζ`. -/
theorem nonempty_sixSweep :
    Nonempty ((sixCells L γ).Sweep sixSource sixTarget ([0, 1, 2, 3, 4, 5] : List (Fin 6))) := by
  let D := sixCells L γ
  let f : Quiver.Path SixObj.a SixObj.b := .cons .nil SixArr.f
  let p : Quiver.Path SixObj.a SixObj.d := .cons .nil SixArr.p
  let S₆ : D.Sweep sixTarget sixTarget [] := .nil _
  let S₅ := PastingDiagram.Sweep.cons (D := D) (5 : Fin 6) (p.cons SixArr.r)
    (.nil : Quiver.Path SixObj.z SixObj.z) S₆
  let S₄ := PastingDiagram.Sweep.cons (D := D) (4 : Fin 6) p
    (Quiver.Hom.toPath (V := SixObj) SixArr.m) S₅
  let S₃ := PastingDiagram.Sweep.cons (D := D) (3 : Fin 6) (.nil : Quiver.Path SixObj.a SixObj.a)
    (.cons (.cons (.cons (.nil : Quiver.Path SixObj.e SixObj.e) SixArr.k) SixArr.l) SixArr.m) S₄
  let S₂ := PastingDiagram.Sweep.cons (D := D) (2 : Fin 6) (.nil : Quiver.Path SixObj.a SixObj.a)
    (.cons (.cons (.cons (.cons (.nil : Quiver.Path SixObj.c SixObj.c) SixArr.j) SixArr.k) SixArr.l)
      SixArr.m) S₃
  let S₁ := PastingDiagram.Sweep.cons (D := D) (1 : Fin 6)
    (.cons (.cons (.cons f SixArr.i) SixArr.j) SixArr.k) (.nil : Quiver.Path SixObj.z SixObj.z) S₂
  exact ⟨.cons (D := D) (0 : Fin 6) f (Quiver.Hom.toPath (V := SixObj) SixArr.h) S₁⟩

/-- The numbers of the 1-cells in the targets of the 2-cells. -/
theorem map_edges_sixCod (i : Fin 6) : ((sixCells L γ).edges (sixCod i)).map sixNumber =
    (![[3, 4, 5], [6, 7], [8], [9, 10], [11, 12], [13]] : Fin 6 → List (Fin 14)) i :=
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl

/-- The place of an object from left to right. -/
def sixRank : SixObj → ℕ
  | .a => 0
  | .b => 1
  | .c => 2
  | .d => 3
  | .e => 4
  | .w => 5
  | .x => 6
  | .y => 7
  | .z => 8

/-- The diagram (B.1.4) has no cycles. -/
theorem six_length_eq_zero (v : SixObj) (p : Quiver.Path v v) : p.length = 0 :=
  length_eq_zero_of_lt sixRank (by rintro _ _ (_ | _) <;> decide) v p

/-- The inner objects of the targets of the 2-cells. -/
theorem mem_of_inner_sixCod (i : Fin 6) (v : SixObj) (h : Inner (D := sixCells L γ) (sixCod i) v) :
    v ∈ (![[.c, .e], [.y], [], [.d], [.x], []] : Fin 6 → List SixObj) i := by
  have key : ∀ (i : Fin 6) (v : SixObj), v ∈ (sixCod i).vertices →
      v ≠ (![.b, .w, .a, .a, .d, .x] : Fin 6 → SixObj) i →
        v ≠ (![.w, .z, .c, .e, .y, .z] : Fin 6 → SixObj) i →
          v ∈ (![[.c, .e], [.y], [], [.d], [.x], []] : Fin 6 → List SixObj) i := by decide
  obtain ⟨-, -, h₁, h₂⟩ := notMem_of_inner (D := sixCells L γ) six_length_eq_zero (p := .nil)
    (q := .nil) h
  obtain ⟨q, r, h, -, -⟩ := h
  exact key i v ((mem_vertices_iff (D := sixCells L γ)).2 ⟨q, r, h⟩) h₁ h₂

/-- The diagram (B.1.4) is well-formed. -/
theorem wellFormed_sixCells : (sixCells L γ).WellFormed := by
  refine wellFormed_iff.2 ⟨SixObj.a, SixObj.z, sixSource, sixTarget, _, ?_, ?_, six_length_eq_zero,
    ?_, .refl _, nonempty_sixSweep L γ, ?_, ?_, ?_⟩
  · rintro (_ | _)
    · exact ⟨fun _ => rfl, fun _ v => ⟨by rintro (_ | _)⟩⟩
    · exact ⟨fun h => ((h .a).false SixArr.f).elim, by rintro ⟨⟩⟩
    · exact ⟨fun h => ((h .b).false SixArr.i).elim, by rintro ⟨⟩⟩
    · exact ⟨fun h => ((h .a).false SixArr.p).elim, by rintro ⟨⟩⟩
    · exact ⟨fun h => ((h .c).false SixArr.j).elim, by rintro ⟨⟩⟩
    · exact ⟨fun h => ((h .b).false SixArr.g).elim, by rintro ⟨⟩⟩
    · exact ⟨fun h => ((h .d).false SixArr.r).elim, by rintro ⟨⟩⟩
    · exact ⟨fun h => ((h .w).false SixArr.l).elim, by rintro ⟨⟩⟩
    · exact ⟨fun h => ((h .w).false SixArr.h).elim, by rintro ⟨⟩⟩
  · rintro (_ | _)
    · exact ⟨fun h => ((h .b).false SixArr.f).elim, by rintro ⟨⟩⟩
    · exact ⟨fun h => ((h .c).false SixArr.i).elim, by rintro ⟨⟩⟩
    · exact ⟨fun h => ((h .e).false SixArr.j).elim, by rintro ⟨⟩⟩
    · exact ⟨fun h => ((h .x).false SixArr.r).elim, by rintro ⟨⟩⟩
    · exact ⟨fun h => ((h .w).false SixArr.k).elim, by rintro ⟨⟩⟩
    · exact ⟨fun h => ((h .z).false SixArr.h).elim, by rintro ⟨⟩⟩
    · exact ⟨fun h => ((h .y).false SixArr.s).elim, by rintro ⟨⟩⟩
    · exact ⟨fun h => ((h .z).false SixArr.m).elim, by rintro ⟨⟩⟩
    · exact ⟨fun _ => rfl, fun _ v => ⟨by rintro (_ | _)⟩⟩
  · change ∀ i : Fin 6, 0 < (sixDom i).length
    intro i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 => exact Nat.succ_pos _
  · intro e
    have key : ∀ m : Fin 14, m ∈ ([0, 1, 2] : List (Fin 14)) ∨ ∃ i : Fin 6,
        m ∈ (![[3, 4, 5], [6, 7], [8], [9, 10], [11, 12], [13]] : Fin 6 → List (Fin 14)) i := by
      decide
    rcases key (sixNumber e) with h | ⟨i, h⟩
    · exact Or.inl ((List.mem_map_of_injective sixNumber_injective).1 h)
    · rw [← map_edges_sixCod L γ i] at h
      exact Or.inr ⟨i, (List.mem_map_of_injective sixNumber_injective).1 h⟩
  · intro (i : Fin 6) e he
    have key : ∀ (i : Fin 6) (m : Fin 14),
        m ∈ (![[3, 4, 5], [6, 7], [8], [9, 10], [11, 12], [13]] : Fin 6 → List (Fin 14)) i →
          m ∉ ([0, 1, 2] : List (Fin 14)) ∧ ∀ j : Fin 6,
            m ∈ (![[3, 4, 5], [6, 7], [8], [9, 10], [11, 12], [13]] : Fin 6 → List (Fin 14)) j →
              i = j := by decide
    obtain ⟨h₁, h₂⟩ := key i (sixNumber e) (map_edges_sixCod L γ i ▸ List.mem_map_of_mem he)
    exact ⟨fun h => h₁ (List.mem_map_of_mem (f := sixNumber) h), fun j hj =>
      h₂ j (map_edges_sixCod L γ j ▸ List.mem_map_of_mem hj)⟩
  · intro (i : Fin 6) v hv
    have key : ∀ (i : Fin 6) (v : SixObj),
        v ∈ (![[.c, .e], [.y], [], [.d], [.x], []] : Fin 6 → List SixObj) i →
          v ∉ sixSource.vertices ∧ ∀ j : Fin 6,
            v ∈ (![[.c, .e], [.y], [], [.d], [.x], []] : Fin 6 → List SixObj) j → i = j := by
      decide
    obtain ⟨h₁, h₂⟩ := key i v (mem_of_inner_sixCod L γ i v hv)
    exact ⟨h₁, fun j hj => h₂ j (mem_of_inner_sixCod L γ j v hj)⟩

end SixCells
section NotWellFormed

/-- A 2-cell on a point is not allowed: by `exists_composite_ne` it can lead to two composites. -/
theorem not_wellFormed_onPoint {x y z : B} {f f' : x ⟶ y} {g g' : y ⟶ z} (α : 𝟙 y ⟶ 𝟙 y)
    (β : f ≫ g ⟶ f' ≫ g') : ¬ (onPoint α β).WellFormed :=
  fun h => lt_irrefl 0 (h.dom_pos (0 : Fin 2))

/-- The objects of a diagram with a face that has no 2-cell. -/
inductive ChordObj
  | a | u | m | v | z

/-- Two 2-cells side by side, from `f` to `f₁`, `f₂` and from `g₁`, `g₂` to `g`, and a 1-cell `c`
from the middle of `f₁`, `f₂` to the middle of `g₁`, `g₂`. -/
inductive ChordArr : ChordObj → ChordObj → Type
  | f : ChordArr .a .m
  | f₁ : ChordArr .a .u
  | f₂ : ChordArr .u .m
  | g₁ : ChordArr .m .v
  | g₂ : ChordArr .v .z
  | g : ChordArr .m .z
  | c : ChordArr .u .v

instance : Quiver ChordObj := ⟨ChordArr⟩

/-- There are five objects. -/
def chordObjEquiv : ChordObj ≃ Fin 5 where
  toFun
    | .a => 0
    | .u => 1
    | .m => 2
    | .v => 3
    | .z => 4
  invFun := ![.a, .u, .m, .v, .z]
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by decide

/-- There are seven 1-cells. -/
def chordArrEquiv : (Σ x y : ChordObj, x ⟶ y) ≃ Fin 7 where
  toFun
    | ⟨_, _, .f⟩ => 0
    | ⟨_, _, .f₁⟩ => 1
    | ⟨_, _, .f₂⟩ => 2
    | ⟨_, _, .g₁⟩ => 3
    | ⟨_, _, .g₂⟩ => 4
    | ⟨_, _, .g⟩ => 5
    | ⟨_, _, .c⟩ => 6
  invFun := ![⟨_, _, .f⟩, ⟨_, _, .f₁⟩, ⟨_, _, .f₂⟩, ⟨_, _, .g₁⟩, ⟨_, _, .g₂⟩, ⟨_, _, .g⟩,
    ⟨_, _, .c⟩]
  left_inv := by rintro ⟨_, _, _ | _⟩ <;> rfl
  right_inv := by decide

instance : Finite ChordObj := .of_equiv _ chordObjEquiv.symm

instance (x y : ChordObj) : Finite (x ⟶ y) :=
  Finite.of_injective (fun e => chordArrEquiv ⟨x, y, e⟩) fun e e' h => by
    simpa using chordArrEquiv.injective h

/-- The diagram of `ChordArr`, with any objects, 1-cells and 2-cells. -/
def chord (L : ChordObj ⥤q B)
    (α : composePath (L.mapPath (.cons .nil ChordArr.f)) ⟶
      composePath (L.mapPath (.cons (.cons .nil ChordArr.f₁) ChordArr.f₂)))
    (β : composePath (L.mapPath (.cons (.cons .nil ChordArr.g₁) ChordArr.g₂)) ⟶
      composePath (L.mapPath (.cons .nil ChordArr.g))) : PastingDiagram B where
  V := ChordObj
  label := L
  n := 2
  cellSrc := ![.a, .m]
  cellTgt := ![.m, .z]
  dom
    | 0 => .cons .nil ChordArr.f
    | 1 => .cons (.cons .nil ChordArr.g₁) ChordArr.g₂
  cod
    | 0 => .cons (.cons .nil ChordArr.f₁) ChordArr.f₂
    | 1 => .cons .nil ChordArr.g
  cell
    | 0 => α
    | 1 => β

/-- A 1-cell across a face leaves a face without a 2-cell. -/
theorem not_wellFormed_chord (L : ChordObj ⥤q B) (α β) : ¬ (chord L α β).WellFormed := by
  intro h
  have h : Nat.card ChordObj + 2 = Nat.card (Σ x y : ChordObj, x ⟶ y) + 1 :=
    card_add_eq_of_wellFormed h
  rw [Nat.card_congr chordObjEquiv, Nat.card_congr chordArrEquiv, Nat.card_fin, Nat.card_fin] at h
  omega

end NotWellFormed


end ComplementaryLemmas.Pasting
