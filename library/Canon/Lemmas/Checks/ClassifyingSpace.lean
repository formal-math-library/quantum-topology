/-
Maps between classifying spaces of groups.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.HomotopyGroups
import Canon.Lemmas.AlgebraicTopology.KanRealization.PointedMaps
import Canon.Lemmas.Checks.PointedHomotopyClasses
import Canon.Lemmas.HigherCat.Nerve

/-!
# Classifying spaces of groups

The realisation of the nerve of a group `G` is a classifying space of `G`: its homotopy groups in
degrees two and higher are trivial, and the based homotopy classes of based maps from the
classifying space of `G` to that of `H` are the homomorphisms from `G` to `H`.

## Main results

* `Checks.ClassifyingSpace.subsingleton_pi`: the higher homotopy groups are trivial.
* `Checks.ClassifyingSpace.bijective_mk_map`: homomorphisms and based homotopy classes.
-/

noncomputable section

universe u

open AlgebraicTopology CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial Topology

namespace Checks.ClassifyingSpace

variable (G : Type u) {H : Type u} [Group G] [Group H]

/-- The vertex of the nerve of a group. -/
def vertex : (nerve (SingleObj G)) _⦋0⦌ :=
  ComposableArrows.mk₀ (SingleObj.star G)

/-- The nerve of a group has only one vertex. -/
theorem eq_vertex (v : (nerve (SingleObj G)) _⦋0⦌) : v = vertex G :=
  nerveEquiv.injective (Subsingleton.elim (α := SingleObj G) _ _)

/-- The homotopy groups of a classifying space in degrees two and higher are trivial. -/
theorem subsingleton_pi (n : ℕ) :
    Subsingleton (π_ (n + 2) (nerveClassifyingSpace G).right (nerveClassifyingSpace G).pt) := by
  have : SSet.KanComplex (nerve (SingleObj G)) := HigherCat.kanComplex_nerve_of_groupoid _
  refine SSet.subsingleton_pi_of_forall_sphere (v := vertex G) (n := n + 1) fun s hs => ?_
  let t : Fin (n + 3) ⥤ SingleObj G := s
  have ht : ∀ {i j : Fin (n + 3)} (f : i ⟶ j), (t.map f : G) = 1 := by
    intro i j f
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {i, j})
      (t := (Finset.univ : Finset (Fin (n + 3)))) (Finset.card_le_two.trans_lt (by simp))
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hk.1)
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hk.2)
    exact congrArg (fun w : Fin (n + 2) ⥤ SingleObj G =>
      (w.map (homOfLE (Fin.succAbove_le_succAbove_iff.1 (leOfHom f))) : G)) (hs k)
  exact CategoryTheory.Functor.hext (fun i => rfl) fun i j f => heq_of_eq (ht f)

variable {G}

/-- A map between nerves of groups comes from a homomorphism of groups. -/
theorem exists_eq_nerveMap (h : nerve (SingleObj G) ⟶ nerve (SingleObj H)) :
    ∃ f : G →* H, h = nerveMap f.toFunctor := by
  let edge : G → (nerve (SingleObj G)) _⦋1⦌ := fun x =>
    ComposableArrows.mk₁ (C := SingleObj G) (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) x
  let val : (nerve (SingleObj H)) _⦋1⦌ → H := fun s => ComposableArrows.map' s 0 1
  have key : ∀ (n : ℕ) (s : Fin (n + 1) ⥤ SingleObj G) {i j : Fin (n + 1)} (a : i ⟶ j),
      ((h.app (op ⦋n⦌) s : Fin (n + 1) ⥤ SingleObj H).map a : H) =
        val (h.app (op ⦋1⦌) (edge (s.map a))) := by
    intro n s i j a
    have e : edge (s.map a) =
        (nerve (SingleObj G)).map (SimplexCategory.mkOfLe i j (leOfHom a)).op s :=
      ComposableArrows.ext₁ rfl rfl (by simp; rfl)
    rw [e]
    exact (congrArg val (ConcreteCategory.congr_hom
      (h.naturality (SimplexCategory.mkOfLe i j (leOfHom a)).op) s)).symm
  let f : G →* H :=
    { toFun x := val (h.app (op ⦋1⦌) (edge x))
      map_one' :=
        let t : Fin 1 ⥤ SingleObj H := h.app (op ⦋0⦌) (vertex G)
        (key 0 (vertex G) (𝟙 (0 : Fin 1))).symm.trans (t.map_id 0)
      map_mul' x y :=
        let s : ComposableArrows (SingleObj G) 2 := ComposableArrows.mk₂ (X₀ := SingleObj.star G)
          (X₁ := SingleObj.star G) (X₂ := SingleObj.star G) y x
        let t : Fin 3 ⥤ SingleObj H := h.app (op ⦋2⦌) s
        let a : (0 : Fin 3) ⟶ 1 := homOfLE (by decide)
        let b : (1 : Fin 3) ⟶ 2 := homOfLE (by decide)
        (key 2 s (a ≫ b)).symm.trans
          ((t.map_comp a b).trans (congrArg₂ (· * ·) (key 2 s b) (key 2 s a))) }
  refine ⟨f, ?_⟩
  ext n s
  exact CategoryTheory.Functor.hext (fun i => rfl) fun i j a => heq_of_eq (key _ s a)

/-- The map of classifying spaces of a homomorphism of groups. -/
def map (f : G →* H) : nerveClassifyingSpace G ⟶ nerveClassifyingSpace H :=
  Under.homMk (SSet.toTop.map (nerveMap f.toFunctor)) (by
    ext
    exact (SSet.toTop_map_realizationPoint _ (vertex G)).trans
      (congrArg SSet.realizationPoint (eq_vertex H _)))

/-- Every based map of classifying spaces is homotopic, by a based homotopy, to the map of exactly
one homomorphism of groups. -/
theorem bijective_mk_map :
    Function.Bijective fun f : G →* H => PointedHomotopyClasses.mk (map f) := by
  have : SSet.KanComplex (nerve (SingleObj H)) := HigherCat.kanComplex_nerve_of_groupoid _
  constructor
  · intro f g h
    have h2 : (SSet.toTop.map (nerveMap f.toFunctor)).hom.HomotopicRel
        (SSet.toTop.map (nerveMap g.toFunctor)).hom
        (Set.range (SSet.toTop.map (SSet.Subcomplex.ofSimplex (vertex G)).ι)) := by
      rw [SSet.range_toTop_map_ofSimplex]
      exact (PointedHomotopyClasses.mk_eq_mk_iff _ _).1 h
    obtain ⟨K, h3, h4, h5⟩ := (SSet.homotopicRel_toTop_map_iff _ _ _).1 h2
    let val : (nerve (SingleObj H)) _⦋1⦌ → H := fun s => ComposableArrows.map' s 0 1
    let V : (nerve (SingleObj G) ⊗ Δ[1] : SSet.{u}) _⦋1⦌ → H := fun p => val (K.app (op ⦋1⦌) p)
    have hV : ∀ y : (nerve (SingleObj G) ⊗ Δ[1] : SSet.{u}) _⦋2⦌,
        V ((nerve (SingleObj G) ⊗ Δ[1] : SSet.{u}).δ 1 y) =
          V ((nerve (SingleObj G) ⊗ Δ[1] : SSet.{u}).δ 0 y) *
            V ((nerve (SingleObj G) ⊗ Δ[1] : SSet.{u}).δ 2 y) := by
      intro y
      let w : Fin 3 ⥤ SingleObj H := K.app (op ⦋2⦌) y
      have hw : ∀ i : Fin 3, K.app (op ⦋1⦌) ((nerve (SingleObj G) ⊗ Δ[1] : SSet.{u}).δ i y) =
          (nerve (SingleObj H)).δ i (K.app (op ⦋2⦌) y) := fun i =>
        ConcreteCategory.congr_hom (K.naturality (SimplexCategory.δ i).op) y
      exact (congrArg val (hw 1)).trans ((w.map_comp (homOfLE (show (0 : Fin 3) ≤ 1 by decide))
        (homOfLE (show (1 : Fin 3) ≤ 2 by decide))).trans
          (congrArg₂ (· * ·) (congrArg val (hw 0)) (congrArg val (hw 2))).symm)
    ext x
    let e : (nerve (SingleObj G)) _⦋1⦌ :=
      ComposableArrows.mk₁ (C := SingleObj G) (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) x
    let i : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
    have hf : V (SSet.ι₀.app (op ⦋1⦌) e) = f x :=
      congrArg val (ConcreteCategory.congr_hom (NatTrans.congr_app h3 (op ⦋1⦌)) e)
    have hg : V (SSet.ι₁.app (op ⦋1⦌) e) = g x :=
      congrArg val (ConcreteCategory.congr_hom (NatTrans.congr_app h4 (op ⦋1⦌)) e)
    have hi : V ⟨SSet.constSimplex (vertex G) 1, i⟩ = 1 := by
      have hmem : SSet.constSimplex (vertex G) 1 ∈
          (SSet.Subcomplex.ofSimplex (vertex G)).obj (op ⦋1⦌) :=
        ⟨(SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op, rfl⟩
      refine (congrArg val (ConcreteCategory.congr_hom (NatTrans.congr_app h5 (op ⦋1⦌))
        ⟨⟨_, hmem⟩, i⟩)).trans ?_
      exact map_one f
    have hext : ∀ p q : (nerve (SingleObj G) ⊗ Δ[1] : SSet.{u}) _⦋1⦌,
        (ComposableArrows.map' p.1 0 1 : G) = ComposableArrows.map' q.1 0 1 →
          (∀ j : Fin 2, SSet.stdSimplex.objEquiv p.2 j = SSet.stdSimplex.objEquiv q.2 j) →
            V p = V q :=
      fun p q h h' => congrArg V (Prod.ext (ComposableArrows.ext₁ rfl rfl (by simpa using h))
        (SSet.stdSimplex.objEquiv.injective (by ext j; exact congrArg _ (h' j))))
    have e1 := hV ⟨(nerve (SingleObj G)).σ 0 e, (Δ[1] : SSet.{u}).σ 1 i⟩
    have e2 := hV ⟨(nerve (SingleObj G)).σ 1 e, (Δ[1] : SSet.{u}).σ 0 i⟩
    calc f x = V ⟨SSet.constSimplex (vertex G) 1, i⟩ * V (SSet.ι₀.app (op ⦋1⦌) e) := by
          rw [hi, hf, one_mul]
      _ = V ⟨e, i⟩ := by
          refine (congrArg₂ (· * ·) (hext _ _ ?_ ?_) (hext _ _ ?_ ?_)).trans
            (e2.symm.trans (hext _ _ ?_ ?_))
          all_goals first | rfl | (intro j; fin_cases j <;> rfl)
      _ = V (SSet.ι₁.app (op ⦋1⦌) e) * V ⟨SSet.constSimplex (vertex G) 1, i⟩ := by
          refine (hext _ _ ?_ ?_).trans
            (e1.trans (congrArg₂ (· * ·) (hext _ _ ?_ ?_) (hext _ _ ?_ ?_)))
          all_goals first | rfl | (intro j; fin_cases j <;> rfl)
      _ = g x := by rw [hi, hg, mul_one]
  · intro c
    obtain ⟨f, rfl⟩ := PointedHomotopyClasses.mk_surjective c
    have hf : f.right (SSet.realizationPoint (vertex G)) = SSet.realizationPoint (vertex H) :=
      PointedHomotopyClasses.map_pt f
    obtain ⟨h, -, hH⟩ := SSet.exists_hom_homotopicRel (SSet.Subcomplex.ofSimplex (vertex G))
      (SSet.const (vertex H)) f.right.hom fun a => by
        rw [SSet.toTop_map_const, ← SSet.realizationPoint_eq_simplexMap]
        have ha : SSet.toTop.map (SSet.Subcomplex.ofSimplex (vertex G)).ι a =
            SSet.realizationPoint (vertex G) := by
          rw [← Set.mem_singleton_iff, ← SSet.range_toTop_map_ofSimplex]
          exact Set.mem_range_self a
        rw [ha]
        exact hf
    obtain ⟨φ, rfl⟩ := exists_eq_nerveMap h
    refine ⟨φ, (PointedHomotopyClasses.mk_eq_mk_iff _ _).2 ?_⟩
    rw [SSet.range_toTop_map_ofSimplex] at hH
    exact hH.symm

end Checks.ClassifyingSpace
