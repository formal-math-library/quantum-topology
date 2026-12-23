/-
Independence of the state sum over labellings of the choice of representatives.
-/
import Canon.Bridge.Proofs.DouglasReutter.Representatives.Starring
import Canon.Bridge.Proofs.DouglasReutter.Locality.Relabel
import Canon.Lemmas.DouglasReutter.Locality.Choices

/-!
# The state sum over labellings does not depend on the representatives

If the sum over the labellings of the faces of good facets is kept when an edge is starred, for
every complete choice of representatives, then two complete choices, from any two palettes, give
the same sum: both are made from one palette with representatives for all triples of its objects,
and the choice may then be changed simplex by simplex.

* `DouglasReutter.Locality.exists_palette_completion`: representatives for all triples.
* `DouglasReutter.Locality.complexSum_eq_of_starFacets_invariant`: the independence.
-/

open Canon Canon.Pachner

namespace DouglasReutter.Locality

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

section Faces

variable {V : Type*} [LinearOrder V] {F : Finset (Finset V)} {P : Finset V} {s t : Finset V}

/-- A face with two or more vertices lies in a 4-simplex. -/
theorem exists_subset_of_mem_facesOf (hs : s ∈ facesOf F P) (h2 : 2 ≤ s.card) :
    ∃ f ∈ F, s ⊆ f := by
  rcases mem_facesOf.1 hs with (rfl | hf) | ⟨z, -, rfl⟩
  · simp at h2
  · exact hf
  · simp at h2

/-- The faces of a face are faces. -/
theorem mem_facesOf_of_subset (hs : s ∈ facesOf F P) (ht : t ⊆ s) (h2 : 2 ≤ t.card) :
    t ∈ facesOf F P :=
  have ⟨f, hf, hsf⟩ := exists_subset_of_mem_facesOf hs (h2.trans (Finset.card_le_card ht))
  mem_facesOf.2 (.inl (.inr ⟨f, hf, ht.trans hsf⟩))

end Faces

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal}

include h in
/-- A palette can be enlarged by representatives of the simple 1-morphisms between any three of
its objects. -/
theorem exists_palette_completion (ω : Palette M) :
    ∃ ω' : Palette M, ω.Le ω' ∧ ω'.obj = ω.obj ∧
      ∃ T : ∀ A X Y : B, Set (M.tensorObj A X ⟶ Y), (∀ A X Y, T A X Y ⊆ ω'.hom A X Y) ∧
        ∀ A ∈ ω.obj, ∀ X ∈ ω.obj, ∀ Y ∈ ω.obj, ∀ f : M.tensorObj A X ⟶ Y, Simple f →
          ∃! g, g ∈ T A X Y ∧ Nonempty (f ≅ g) := by
  let T : ∀ A X Y : B, Set (M.tensorObj A X ⟶ Y) := fun A X Y =>
    {g | A ∈ ω.obj ∧ X ∈ ω.obj ∧ Y ∈ ω.obj ∧
      ∃ q : {q : Quotient (isIsomorphicSetoid (M.tensorObj A X ⟶ Y)) // Simple q.out},
        q.1.out = g}
  refine ⟨⟨ω.obj, fun A X Y => ω.hom A X Y ∪ T A X Y, ω.finite_obj, fun A X Y => ?_,
    ω.isSimple_of_mem, ?_, ?_⟩, ⟨subset_rfl, fun _ _ _ => Set.subset_union_left⟩, rfl, T,
    fun _ _ _ => Set.subset_union_right, fun A hA X hX Y hY f hf => ?_⟩
  · have := (h.isFiniteSemisimpleCategory (M.tensorObj A X) Y).finite_simpleClasses
    exact (ω.finite_hom A X Y).union ((Set.finite_range fun q :
      {q : Quotient (isIsomorphicSetoid (M.tensorObj A X ⟶ Y)) // Simple q.out} => q.1.out).subset
        fun g hg => hg.2.2.2)
  · rintro A X Y g (hg | ⟨-, -, -, q, rfl⟩)
    exacts [ω.simple_of_mem hg, q.2]
  · rintro A X Y g (hg | hg)
    exacts [ω.mem_obj_of_mem_hom hg, ⟨hg.1, hg.2.1, hg.2.2.1⟩]
  · obtain ⟨i⟩ : Nonempty ((⟦f⟧ : Quotient (isIsomorphicSetoid _)).out ≅ f) :=
      Quotient.mk_out (s := isIsomorphicSetoid _) f
    refine ⟨_, ⟨⟨hA, hX, hY, ⟨⟦f⟧, Simple.of_iso i⟩, rfl⟩, ⟨i.symm⟩⟩, ?_⟩
    rintro g ⟨⟨-, -, -, q, rfl⟩, ⟨j⟩⟩
    exact congrArg Quotient.out ((Quotient.out_eq q.1).symm.trans
      (Quotient.sound (⟨j.symm⟩ : Nonempty (q.1.out ≅ f))))

variable [IsAlgClosed k] (S : Pivotal P)

open scoped Classical in
/-- **Independence of the representatives.**  If starring an edge of good facets keeps the sum
for every complete choice, then the sum is the same for all complete choices from all
palettes. -/
theorem complexSum_eq_of_starFacets_invariant {V : Type*} [LinearOrder V] [Infinite V]
    (pts : Finset V)
    (hstar : ∀ (ρ : Palette M) (R : Choice ρ V), R.IsComplete → ∀ F σ u v w, IsGoodFacets F →
      IsCoherent F σ → (∀ z ∈ pts, ∀ f ∈ F, z ∉ f) → u ≠ v → (∀ f ∈ F, w ∉ f) → w ∉ pts →
      (∃ f ∈ F, {u, v} ⊆ f) → ∀ f₀ : Finset V → Label ρ k,
        complexSum h S R (starSign σ u v w) (facesOf (starFacets F u v w) pts) f₀ =
          complexSum h S R σ (facesOf F pts) f₀)
    {F : Finset (Finset V)} {σ : Finset V → ℤˣ} (hF : IsGoodFacets F) (hσ : IsCoherent F σ)
    (hpts : ∀ z ∈ pts, ∀ f ∈ F, z ∉ f) {ω ω' : Palette M} {R : Choice ω V} {R' : Choice ω' V}
    (hR : R.IsComplete) (hR' : R'.IsComplete) (f₀ : Finset V → Label ω k)
    (f₀' : Finset V → Label ω' k) :
    complexSum h S R σ (facesOf F pts) f₀ = complexSum h S R' σ (facesOf F pts) f₀' := by
  obtain ⟨ρ, hle, hρ, T, hT, hTc⟩ := exists_palette_completion h
    (ω := ⟨ω.obj ∪ ω'.obj, fun A X Y => ω.hom A X Y ∪ ω'.hom A X Y,
      ω.finite_obj.union ω'.finite_obj, fun A X Y => (ω.finite_hom A X Y).union
        (ω'.finite_hom A X Y), fun hA => hA.elim ω.isSimple_of_mem ω'.isSimple_of_mem,
      fun hf => hf.elim ω.simple_of_mem ω'.simple_of_mem,
      fun hf => hf.elim
        (fun hf => have hm := ω.mem_obj_of_mem_hom hf; ⟨.inl hm.1, .inl hm.2.1, .inl hm.2.2⟩)
        (fun hf => have hm := ω'.mem_obj_of_mem_hom hf; ⟨.inr hm.1, .inr hm.2.1, .inr hm.2.2⟩)⟩)
  have hl : ω.Le ρ := ⟨Set.subset_union_left.trans hle.obj,
    fun A X Y => Set.subset_union_left.trans (hle.hom A X Y)⟩
  have hl' : ω'.Le ρ := ⟨Set.subset_union_right.trans hle.obj,
    fun A X Y => Set.subset_union_right.trans (hle.hom A X Y)⟩
  -- the data a complete choice may have at a simplex
  let objComplete (E : Set B) : Prop :=
    ∀ A : B, IsSimple A → ∃! X : B, X ∈ E ∧ Nonempty (Bicategory.Equivalence A X)
  let homComplete (A X Y : B) (H : Set (M.tensorObj A X ⟶ Y)) : Prop :=
    ∀ f : M.tensorObj A X ⟶ Y, Simple f → ∃! g, g ∈ H ∧ Nonempty (f ≅ g)
  let D := {p : Set B × (∀ A X Y : B, Set (M.tensorObj A X ⟶ Y)) //
    p.1 ⊆ ρ.obj ∧ objComplete p.1 ∧ (∀ A X Y, p.2 A X Y ⊆ ρ.hom A X Y) ∧
      ∀ A ∈ ρ.obj, ∀ X ∈ ρ.obj, ∀ Y ∈ ρ.obj, homComplete A X Y (p.2 A X Y)}
  let choiceOf (x : Finset V → D) : Choice ρ V :=
    ⟨fun s => (x s).1.1, fun s => (x s).1.2, fun s => (x s).2.1, fun s => (x s).2.2.2.1⟩
  have hc : ∀ x, (choiceOf x).IsComplete := fun x =>
    ⟨fun e _ => (x e).2.2.1, fun a b c _ _ A hA X hX Y hY =>
      (x {a, b, c}).2.2.2.2 A ((x _).2.1 hA) X ((x _).2.1 hX) Y ((x _).2.1 hY)⟩
  obtain ⟨z⟩ : Nonempty V := inferInstance
  obtain ⟨z', hz'⟩ := exists_ne z
  have key : ∀ Q : Choice ρ V, Q.IsComplete → ∃ x : Finset V → D,
      complexSum h S Q σ (facesOf F pts) (fun s => Label.map k hl (f₀ s)) =
        complexSum h S (choiceOf x) σ (facesOf F pts) (fun s => Label.map k hl (f₀ s)) := by
    intro Q hQ
    refine ⟨fun s => ⟨(if objComplete (Q.obj s) then Q.obj s else Q.obj {z', z},
      fun A X Y => if homComplete A X Y (Q.hom s A X Y) then Q.hom s A X Y else T A X Y),
      ?_, ?_, fun A X Y => ?_, fun A hA X hX Y hY => ?_⟩, ?_⟩
    · dsimp only
      split_ifs <;> exact Q.obj_subset _
    · dsimp only
      split_ifs with he
      exacts [he, hQ.1 _ (Finset.card_pair hz')]
    · dsimp only
      split_ifs
      exacts [Q.hom_subset _ A X Y, hT A X Y]
    · dsimp only
      split_ifs with he
      exacts [he, hTc A (hρ ▸ hA) X (hρ ▸ hX) Y (hρ ▸ hY)]
    · refine complexSum_congr_choice h S σ (fun _ hs _ => mem_facesOf_of_subset hs)
        (fun e _ he => ?_) (fun a b c hab hbc _ A hA X hX Y hY => ?_) _
      · exact (if_pos (hQ.1 e he)).symm
      · exact (if_pos (hQ.2 a b c hab hbc A hA X hX Y hY)).symm
  obtain ⟨x, hx⟩ := key (R.map hl) (hR.map hl)
  obtain ⟨x', hx'⟩ := key (R'.map hl') (hR'.map hl')
  have hD : ∀ s ∈ facesOf F pts, ∀ t ⊆ s, 2 ≤ t.card → t ∈ facesOf F pts :=
    fun _ hs _ => mem_facesOf_of_subset hs
  rw [← complexSum_map h S σ R hl hD f₀ (fun s => Label.map k hl (f₀ s)), hx,
    ← complexSum_map h S σ R' hl' hD f₀' (fun s => Label.map k hl (f₀ s)), hx']
  refine SingularPachner.eq_of_starFacets_invariant
    (fun x F σ => complexSum h S (choiceOf x) σ (facesOf F pts)
      fun s => Label.map k hl (f₀ s)) pts
    (fun y y' G τ hy => ?_) (fun y G τ a b c hG hτ hp hab hc' hcp he =>
      hstar ρ _ (hc y) G τ a b c hG hτ hp hab hc' hcp he _) hF hσ hpts x x'
  refine complexSum_congr_choice h S τ (fun _ hs _ => mem_facesOf_of_subset hs)
    (fun e he h2 => ?_) (fun a b c hab hbc habc A _ X _ Y _ => ?_) _
  · exact congrArg (·.1.1) (hy e (.inl h2) (exists_subset_of_mem_facesOf he h2.ge))
  · have h3 : ({a, b, c} : Finset V).card = 3 :=
      Finset.card_eq_three.2 ⟨a, b, c, hab.ne, (hab.trans hbc).ne, hbc.ne, rfl⟩
    exact congrFun (congrFun (congrFun (congrArg (·.1.2)
      (hy _ (.inr h3) (exists_subset_of_mem_facesOf habc (by omega)))) A) X) Y

end DouglasReutter.Locality
