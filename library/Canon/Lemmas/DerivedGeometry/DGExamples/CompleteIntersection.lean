import Canon.Lemmas.DerivedGeometry.Presentation.KoszulResolution
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Koszul.Algebra

/-!
# Semifree models of complete intersections

An algebra of finite dimension other than one, placed in degree zero, is not semifree.  The semifree
algebra of a regular sequence of equations, with a generator of degree one for each equation, maps
onto the ring that they define, placed in degree zero, with acyclic kernel.

* `DerivedGeometry.not_isSemifree_ofAlgebra`: algebras of finite dimension.
* `DerivedGeometry.Koszul.nonempty_iso_koszul`: the algebra of a list of equations.
* `DerivedGeometry.Koszul.exists_surjective_ofAlgebra`: the map onto the ring.
-/

universe u

open CategoryTheory CommDGAlgCat MvPolynomial RingTheory

namespace DerivedGeometry

/-- An algebra of finite dimension at least two over a field, placed in degree zero, is not
semifree: its generators would have to lie in degree zero, and their powers would be independent. -/
theorem not_isSemifree_ofAlgebra {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B]
    (hB : 1 < Module.finrank k B) : ¬ IsSemifree (ofAlgebra k B) := by
  classical
  rintro ⟨ι, _, x, deg, hx, -, b, hb⟩
  have : Module.Finite k B := Module.finite_of_finrank_pos (by omega)
  have : Nontrivial B := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  have : Finite {e : ι →₀ ℕ // ∀ i, Odd (deg i) → e i ≤ 1} :=
    Module.Finite.finite_basis (R := k) (M := B) b
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · have h1 : Nat.card {e : ι →₀ ℕ // ∀ i, Odd (deg i) → e i ≤ 1} = 1 :=
      Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨⟨0, fun i => by simp⟩⟩⟩
    exact hB.ne' ((Module.finrank_eq_nat_card_basis b).trans h1)
  · have hd : deg i = 0 := by
      by_contra hne
      refine b.ne_zero ⟨Finsupp.single i 1, fun j _ => by
        rw [Finsupp.single_apply]; split <;> omega⟩ ?_
      rw [hb]
      have h0 : x i = 0 := eq_zero_of_mem_degreeZeroDeg (by exact_mod_cast hne) (hx i)
      simp [orderedMonomial, h0]
    have hmem : ∀ n : ℕ, ∀ j, Odd (deg j) → Finsupp.single i n j ≤ 1 := fun n j hj => by
      rcases eq_or_ne i j with rfl | hij
      · simp [hd] at hj
      · simp [Finsupp.single_eq_of_ne hij.symm]
    have : Finite ℕ := Finite.of_injective (fun n => (⟨_, hmem n⟩ :
      {e : ι →₀ ℕ // ∀ i, Odd (deg i) → e i ≤ 1})) fun n m h =>
        Finsupp.single_injective i (congrArg Subtype.val h)
    exact not_finite ℕ

namespace Koszul

variable {k : Type u} [CommRing k] [Algebra ℚ k] {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) k)

/-- The semifree algebra of equations is the Koszul algebra of the list of them. -/
theorem nonempty_iso_koszul : Nonempty (algebra f ≅ koszul (List.ofFn f)) := by
  have hl : (List.ofFn f).length = m := List.length_ofFn
  have hget : ∀ j, (List.ofFn f).get j = f (j.cast hl) := fun j => List.get_ofFn f j
  obtain ⟨u, hu, hu'⟩ := exists_hom f (fun i => koszulPoint (List.ofFn f) (X i))
    (fun j => (koszulCells (List.ofFn f)).gen ⟨Sum.inr (j.cast hl.symm)⟩)
    (fun j => (koszulCells (List.ofFn f)).gen_mem ⟨Sum.inr (j.cast hl.symm)⟩) fun j => by
      refine (d_koszulGen (List.ofFn f) (j.cast hl.symm)).trans ?_
      rw [hget]
      exact DFunLike.congr_fun (show (zeroCycles _).val.comp (koszulPoint (List.ofFn f)) =
        Presentation.substitution fun i => koszulPoint (List.ofFn f) (X i) from
          MvPolynomial.algHom_ext fun i => (Presentation.substitution_X
            (fun i => koszulPoint (List.ofFn f) (X i)) i).symm) (f j)
  obtain ⟨v, hv⟩ := exists_koszul_hom (List.ofFn f) (T := algebra f) (aeval (coordinate f))
    (fun j => ⟨(generators f).gen (eqIndex f (j.cast hl)),
      (generators f).gen_mem (eqIndex f (j.cast hl))⟩) fun j => by
      rw [hget]
      exact d_gen_eq f (j.cast hl)
  refine ⟨u, v, (generators f).hom_ext fun i => ?_, koszul_hom_ext _ fun i => ?_⟩
  · obtain ⟨l, rfl⟩ | ⟨j, rfl⟩ := index_cases f i
    · refine (congrArg v.hom.toAlgHom ((hu l).trans (koszulPoint_X _ l))).trans ((hv _).trans ?_)
      exact congrArg Subtype.val (aeval_X (coordinate f) l)
    · exact (congrArg v.hom.toAlgHom (hu' j)).trans (hv _)
  · refine (congrArg u.hom.toAlgHom (hv i)).trans ?_
    obtain ⟨l | j⟩ := i
    · refine (congrArg u.hom.toAlgHom (congrArg Subtype.val (aeval_X (coordinate f) l))).trans ?_
      exact (hu l).trans (koszulPoint_X _ l)
    · exact hu' (j.cast hl)

/-- **The semifree model of a complete intersection**: for a regular sequence of equations, the
algebra maps onto the ring that they define with acyclic kernel. -/
theorem exists_surjective_ofAlgebra {B : Type u} [CommRing B] [Algebra k B]
    (hf : Sequence.IsWeaklyRegular (MvPolynomial (Fin n) k) (List.ofFn f))
    {φ : MvPolynomial (Fin n) k →ₐ[k] B} (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span (Set.range f)) :
    ∃ π : algebra f ⟶ ofAlgebra k B, Function.Surjective π.hom.toAlgHom ∧
      ∀ a, π.hom.toAlgHom a = 0 → (algebra f).obj.d a = 0 →
        ∃ c, π.hom.toAlgHom c = 0 ∧ (algebra f).obj.d c = a := by
  obtain ⟨e⟩ := nonempty_iso_koszul f
  obtain ⟨π, hπ, h⟩ := exists_koszul_primitive (List.ofFn f) hf hφ (hker.trans
    (congrArg Ideal.span (Set.ext fun p => (List.mem_ofFn' f p).symm)))
  have he : ∀ a, e.inv.hom.toAlgHom (e.hom.hom.toAlgHom a) = a :=
    fun a => congrArg (fun g : algebra f ⟶ algebra f => g.hom.toAlgHom a) e.hom_inv_id
  have he' : ∀ b, e.hom.hom.toAlgHom (e.inv.hom.toAlgHom b) = b :=
    fun b => congrArg (fun g : koszul (List.ofFn f) ⟶ _ => g.hom.toAlgHom b) e.inv_hom_id
  refine ⟨e.hom ≫ π, hπ.comp fun b => ⟨_, he' b⟩, fun a ha hda => ?_⟩
  obtain ⟨c, hc, hdc⟩ := h (e.hom.hom.toAlgHom a) ha
    ((e.hom.hom.map_d a).symm.trans ((congrArg e.hom.hom.toAlgHom hda).trans (map_zero _)))
  refine ⟨e.inv.hom.toAlgHom c, (congrArg π.hom.toAlgHom (he' c)).trans hc, ?_⟩
  exact (e.inv.hom.map_d c).symm.trans ((congrArg e.inv.hom.toAlgHom hdc).trans (he a))

end Koszul

end DerivedGeometry
