import Canon.CategoryTheory.Bicategory.Adjunctible
import Canon.CategoryTheory.Bicategory.TwoCore
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop

/-!
# Adjoints that repeat up to equivalence

Suppose that a 1-cell `f : a ⟶ b` of a bicategory has a left adjoint `h` and a right adjoint `g`,
and that the two differ only by equivalences of `b` and of `a`.  Then every further adjoint of `f`
is `f` or `g` up to equivalences, so `f` has all adjoints.  A 1-cell with all adjoints is a member
of a chain `⋯ ⊣ f n ⊣ g n ⊣ f (n + 1) ⊣ ⋯` indexed by the integers.

## Main results

* `CategoryTheory.Bicategory.HasAllAdjoints.of_adjoints_equivalence`: the first statement.
* `CategoryTheory.Bicategory.HasAllAdjoints.exists_chain`: the second one.
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c d : B}

/-- An adjunction `f ⊣ g` may be carried along isomorphisms `f ≅ f'` and `g ≅ g'`. -/
theorem Adjunction.nonempty_congr {f f' : a ⟶ b} {g g' : b ⟶ a} (adj : f ⊣ g) (d : f ≅ f')
    (e : g ≅ g') : Nonempty (f' ⊣ g') := by
  refine ⟨Adjunction.ofIsoLeft ⟨adj.unit ≫ f ◁ e.hom, e.inv ▷ f ≫ adj.counit, ?_, ?_⟩ d⟩
  · calc
      _ = 𝟙 _ ⊗≫ adj.unit ▷ f ⊗≫ f ◁ (e.hom ≫ e.inv) ▷ f ⊗≫ f ◁ adj.counit ⊗≫ 𝟙 _ := by
        dsimp only [leftZigzag]
        bicategory
      _ = 𝟙 _ ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]
        dsimp only [leftZigzag]
        bicategory
      _ = _ := by
        rw [adj.left_triangle]
        bicategory
  · calc
      _ = 𝟙 _ ⊗≫ g' ◁ adj.unit ⊗≫ ((g' ≫ f) ◁ e.hom ≫ (e.inv ▷ f ≫ adj.counit) ▷ g') ⊗≫
            𝟙 _ := by
        dsimp only [rightZigzag]
        bicategory
      _ = 𝟙 _ ⊗≫ (g' ◁ adj.unit ≫ e.inv ▷ (f ≫ g)) ⊗≫ adj.counit ▷ g ⊗≫ e.hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        bicategory
      _ = 𝟙 _ ⊗≫ e.inv ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ e.hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        dsimp only [rightZigzag]
        bicategory
      _ = 𝟙 _ ⊗≫ (e.inv ≫ e.hom) ⊗≫ 𝟙 _ := by
        rw [adj.right_triangle]
        bicategory
      _ = _ := by
        rw [Iso.inv_hom_id]
        bicategory

/-- An equivalence `p` has an inverse `p'` that is left adjoint and right adjoint to it. -/
theorem IsEquivalence.exists_adjoint {p : a ⟶ b} (hp : IsEquivalence p) :
    ∃ p' : b ⟶ a, IsEquivalence p' ∧ Nonempty (p ⊣ p') ∧ Nonempty (p' ⊣ p) := by
  have key {x y : B} {f : x ⟶ y} {g : y ⟶ x} (η : 𝟙 x ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 y) : f ⊣ g :=
    let e := Equivalence.mkOfAdjointifyCounit η ε
    ⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩
  obtain ⟨p', ⟨η⟩, ⟨ε⟩⟩ := hp
  exact ⟨p', ⟨p, ⟨ε.symm⟩, ⟨η.symm⟩⟩, ⟨key η ε⟩, ⟨key ε.symm η.symm⟩⟩

/-- If `s` is left adjoint to `t` then a composite of `s` with equivalences is left adjoint to a
composite of `t` with equivalences. -/
theorem Adjunction.exists_comp_equivalence {s : a ⟶ b} {t : b ⟶ a} (adj : s ⊣ t) {p : c ⟶ a}
    {q : b ⟶ d} (hp : IsEquivalence p) (hq : IsEquivalence q) :
    ∃ (q' : d ⟶ b) (p' : a ⟶ c), IsEquivalence q' ∧ IsEquivalence p' ∧
      Nonempty (p ≫ s ≫ q ⊣ q' ≫ t ≫ p') := by
  obtain ⟨p', hp', ⟨adjp⟩, -⟩ := hp.exists_adjoint
  obtain ⟨q', hq', ⟨adjq⟩, -⟩ := hq.exists_adjoint
  exact ⟨q', p', hq', hp', (adjp.comp (adj.comp adjq)).nonempty_congr (.refl _) (α_ _ _ _)⟩

/-- If `s` is left adjoint to `t` then a composite of `t` with equivalences is right adjoint to a
composite of `s` with equivalences. -/
theorem Adjunction.exists_equivalence_comp {s : a ⟶ b} {t : b ⟶ a} (adj : s ⊣ t) {p : c ⟶ b}
    {q : a ⟶ d} (hp : IsEquivalence p) (hq : IsEquivalence q) :
    ∃ (q' : d ⟶ a) (p' : b ⟶ c), IsEquivalence q' ∧ IsEquivalence p' ∧
      Nonempty (q' ≫ s ≫ p' ⊣ p ≫ t ≫ q) := by
  obtain ⟨p', hp', -, ⟨adjp⟩⟩ := hp.exists_adjoint
  obtain ⟨q', hq', -, ⟨adjq⟩⟩ := hq.exists_adjoint
  exact ⟨q', p', hq', hp', (adjq.comp (adj.comp adjp)).nonempty_congr (.refl _) (α_ _ _ _)⟩

/-- If the left adjoint `h` and the right adjoint `g` of a 1-cell `f : a ⟶ b` differ by equivalences
of `b` and of `a`, then `f` has all adjoints. -/
theorem HasAllAdjoints.of_adjoints_equivalence {f : a ⟶ b} {g h : b ⟶ a} (fg : f ⊣ g)
    (hf : h ⊣ f) (u : b ≌ b) (v : a ≌ a) (i : g ≅ u.hom ≫ h ≫ v.hom) : HasAllAdjoints f := by
  have hu : IsEquivalence u.hom := ⟨u.inv, ⟨u.unit⟩, ⟨u.counit⟩⟩
  have hu' : IsEquivalence u.inv := ⟨u.hom, ⟨u.counit.symm⟩, ⟨u.unit.symm⟩⟩
  have hv : IsEquivalence v.hom := ⟨v.inv, ⟨v.unit⟩, ⟨v.counit⟩⟩
  have hv' : IsEquivalence v.inv := ⟨v.hom, ⟨v.counit.symm⟩, ⟨v.unit.symm⟩⟩
  let j : h ≅ u.inv ≫ g ≫ v.inv :=
    Iso.refl h ≪⊗≫ whiskerLeftIso h v.unit ≪⊗≫
      whiskerRightIso u.counit.symm (h ≫ v.hom ≫ v.inv) ≪⊗≫
      whiskerLeftIso u.inv (whiskerRightIso i.symm v.inv)
  refine ⟨fun x y k =>
    (∃ (p : x ⟶ a) (q : b ⟶ y), IsEquivalence p ∧ IsEquivalence q ∧ Nonempty (p ≫ f ≫ q ≅ k)) ∨
      ∃ (p : x ⟶ b) (q : a ⟶ y), IsEquivalence p ∧ IsEquivalence q ∧ Nonempty (p ≫ g ≫ q ≅ k),
    ?_, Or.inl ⟨𝟙 a, 𝟙 b, .id a, .id b, ⟨λ_ _ ≪≫ ρ_ f⟩⟩⟩
  rintro x y k (⟨p, q, hp, hq, ⟨e⟩⟩ | ⟨p, q, hp, hq, ⟨e⟩⟩)
  · obtain ⟨q', p', hq', hp', ⟨adj⟩⟩ := hf.exists_equivalence_comp hp hq
    obtain ⟨q'', p'', hq'', hp'', ⟨adj'⟩⟩ := fg.exists_comp_equivalence hp hq
    exact ⟨⟨_, Or.inr ⟨q' ≫ u.inv, v.inv ≫ p', hq'.comp hu', hv'.comp hp',
      ⟨Iso.refl _ ≪⊗≫ whiskerLeftIso q' (whiskerRightIso j.symm p')⟩⟩,
      adj.nonempty_congr (.refl _) e⟩,
      ⟨_, Or.inr ⟨q'', p'', hq'', hp'', ⟨.refl _⟩⟩, adj'.nonempty_congr e (.refl _)⟩⟩
  · obtain ⟨q', p', hq', hp', ⟨adj⟩⟩ := fg.exists_equivalence_comp hp hq
    obtain ⟨q'', p'', hq'', hp'', ⟨adj'⟩⟩ :=
      hf.exists_comp_equivalence (hp.comp hu) (hv.comp hq)
    exact ⟨⟨_, Or.inl ⟨q', p', hq', hp', ⟨.refl _⟩⟩, adj.nonempty_congr (.refl _) e⟩,
      ⟨_, Or.inl ⟨q'', p'', hq'', hp'', ⟨.refl _⟩⟩,
        adj'.nonempty_congr (Iso.refl _ ≪⊗≫ whiskerLeftIso p (whiskerRightIso i.symm q) ≪≫ e)
          (.refl _)⟩⟩

/-- A 1-cell `f` with all adjoints is a member of a chain `⋯ ⊣ F n ⊣ G n ⊣ F (n + 1) ⊣ ⋯` indexed
by the integers. -/
theorem HasAllAdjoints.exists_chain {f : a ⟶ b} (hf : HasAllAdjoints f) :
    ∃ (F : ℤ → (a ⟶ b)) (G : ℤ → (b ⟶ a)), F 0 = f ∧
      ∀ n, Nonempty (F n ⊣ G n) ∧ Nonempty (G n ⊣ F (n + 1)) := by
  obtain ⟨P, hP, hPf⟩ := hf
  have next (k : {k : a ⟶ b // P k}) : ∃ l : {k : a ⟶ b // P k}, ∃ g : b ⟶ a,
      Nonempty (k.1 ⊣ g) ∧ Nonempty (g ⊣ l.1) := by
    obtain ⟨-, g, hg, adj⟩ := hP k.1 k.2
    obtain ⟨-, l, hl, adj'⟩ := hP g hg
    exact ⟨⟨l, hl⟩, g, adj, adj'⟩
  have prev (k : {k : a ⟶ b // P k}) : ∃ l : {k : a ⟶ b // P k}, ∃ g : b ⟶ a,
      Nonempty (l.1 ⊣ g) ∧ Nonempty (g ⊣ k.1) := by
    obtain ⟨⟨g, hg, adj⟩, -⟩ := hP k.1 k.2
    obtain ⟨⟨l, hl, adj'⟩, -⟩ := hP g hg
    exact ⟨⟨l, hl⟩, g, adj', adj⟩
  choose s hs using next
  choose t ht using prev
  let F : ℤ → {k : a ⟶ b // P k}
    | .ofNat n => s^[n] ⟨f, hPf⟩
    | .negSucc n => t^[n + 1] ⟨f, hPf⟩
  have hF (n : ℤ) : ∃ g : b ⟶ a, Nonempty ((F n).1 ⊣ g) ∧ Nonempty (g ⊣ (F (n + 1)).1) := by
    obtain n | _ | n := n
    · have h := hs (F (.ofNat n))
      rwa [← Function.iterate_succ_apply' s n] at h
    · exact ht ⟨f, hPf⟩
    · have h := ht (F (.negSucc n))
      rwa [← Function.iterate_succ_apply' t (n + 1)] at h
  choose G hG using hF
  exact ⟨fun n => (F n).1, G, rfl, hG⟩

end CategoryTheory.Bicategory
