import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.MooreEquivalence
import Canon.Lemmas.DerivedGeometry.FlatDescent.SimplicialComplexLifting

/-!
# Equivalences onto the cycles of one degree lower

Let `0 → A → P → Q → 0` be an exact sequence of simplicial abelian groups in which `P` has no
homotopy, let `C` be a fillable complex, and let `Φ : P → C` in degree `e` restrict to cycles on
`A` and have the differential factor through `Q`. If the map from `A` to the cycles of degree `e`
is a Moore equivalence and the vertices of degree `e - 1` have no homology, then so is the map from
`Q` to the cycles of degree `e - 1`: the connecting maps correspond.

* `DerivedGeometry.IsFillable.isMooreEquivalence_of_exact`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry

variable {C : SimplicialComplexes.{u}} {A P Q : SimplicialObject AddCommGrpCat.{u}} {e e' : ℤ}

/-- The maps to the cycles of one degree lower corresponding to each other along an exact
sequence with a middle term without homotopy. -/
theorem IsFillable.isMooreEquivalence_of_exact (hC : IsFillable C) (he : e' + 1 = e)
    (ι : A ⟶ P) (π : P ⟶ Q) (hι : ∀ d, Function.Injective (ι.app d))
    (hπ : ∀ d, Function.Surjective (π.app d))
    (hexact : ∀ d (x : P.obj d), π.app d x = 0 ↔ ∃ a, ι.app d a = x)
    (hP : ∀ (n : ℕ) (x : P _⦋n⦌), HasNoFaces x → IsMooreNull x)
    (f : A ⟶ cyclesObj C e) (g : Q ⟶ cyclesObj C e') (Φ : P ⟶ C.X e)
    (hΦι : ∀ d (a : A.obj d), Φ.app d (ι.app d a) = (f.app d a).1)
    (hΦπ : ∀ d (x : P.obj d), (C.d e e').app d (Φ.app d x) = (g.app d (π.app d x)).1)
    (hf : IsMooreEquivalence f)
    (hvert : ∀ b : (cyclesObj C e').obj (op ⦋0⦌), ∃ w, (C.d e e').app _ w = b.1) :
    IsMooreEquivalence g := by
  have cyc : ∀ {i : ℤ} {d : SimplexCategoryᵒᵖ} (z : (cyclesObj C i).obj d) (i' : ℤ),
      (C.d i i').app d z.1 = 0 := fun z i' => AddSubgroup.mem_iInf.1 z.2 i'
  have hd : ∀ (e'' : ℤ) {d : SimplexCategoryᵒᵖ} (x : (C.X e).obj d),
      (C.d e e').app d x = 0 → (C.d e e'').app d x = 0 := fun e'' d x hx => by
    by_cases h : e'' = e'
    · rw [h, hx]
    · rw [C.shape e e'' (fun hh => h (by simp [ComplexShape.down] at hh; omega))]
      rfl
  have hπι : ∀ d (a : A.obj d), π.app d (ι.app d a) = 0 := fun d a => (hexact d _).2 ⟨a, rfl⟩
  -- the connecting element of a simplex without faces
  have lift : ∀ {m : ℕ} (y : P _⦋m + 1⦌), (∀ j, j ≠ 0 → P.δ j y = 0) →
      ∀ (x' : A _⦋m⦌), ι.app _ x' = P.δ 0 y → HasNoFaces x' := fun {m} y hy x' hx' => by
    cases m with
    | zero => trivial
    | succ r =>
      exact fun l => hι _ ((app_δ_apply ι l x').trans (by
        rw [hx', map_zero]
        exact hasNoFaces_δ_zero hy l))
  refine ⟨fun n x hx hgx => ?_, fun n b hb => ?_⟩
  · cases n with
    | zero =>
      obtain ⟨y, rfl⟩ := hπ _ x
      exact (hP 0 y trivial).map π
    | succ m =>
      obtain ⟨W, hW₀, hW⟩ := hgx
      obtain ⟨U, hU, hdU⟩ := hC.horn e e' he (m + 1) 0 W.1 (cyc W)
        fun j hj => congrArg Subtype.val (hW j hj)
      have hu := hasNoFaces_δ_zero (A := C.X e) hU
      obtain ⟨y, hyx, hy⟩ := exists_preimage_horn π 0 (hπ _) (fun j _ => hx j)
      obtain ⟨x', hx'⟩ := (hexact _ (P.δ 0 y)).1 (by rw [app_δ_apply, hyx]; exact hx 0)
      have hdu : (C.d e e').app _ (SimplicialObject.δ (C.X e) 0 U) = (g.app _ x).1 := by
        rw [app_δ, hdU]
        exact congrArg Subtype.val hW₀
      -- the correction is a cycle vanishing away from the face `0`
      have hcyc : (C.d e e').app _ (Φ.app _ y - SimplicialObject.δ (C.X e) 0 U) = 0 := by
        rw [map_sub, hdu, hΦπ, hyx, sub_self]
      let Z : (cyclesObj C e).obj (op ⦋m + 1⦌) :=
        ⟨Φ.app _ y - SimplicialObject.δ (C.X e) 0 U,
          AddSubgroup.mem_iInf.2 fun e'' => hd e'' _ hcyc⟩
      have hfx' : IsMooreNull (f.app _ x') := by
        refine ⟨Z, Subtype.ext ?_, fun j hj => Subtype.ext ?_⟩
        · show SimplicialObject.δ (C.X e) 0 (Φ.app _ y - _) = (f.app _ x').1
          rw [map_sub, hu 0, sub_zero, ← app_δ, ← hΦι, hx']
        · show SimplicialObject.δ (C.X e) j (Φ.app _ y - _) = 0
          rw [map_sub, hu j, sub_zero, ← app_δ, hy j hj, map_zero]
      obtain ⟨v, hv₀, hv⟩ := hf.injective x' (lift y hy x' hx') hfx'
      have hy' : HasNoFaces (y - ι.app _ v) := fun (j : Fin (m + 2)) => by
        rw [map_sub, ← app_δ_apply ι j v]
        by_cases hj : j = 0
        · subst hj
          rw [hv₀, hx', sub_self]
        · rw [hv j hj, hy j hj, map_zero, sub_zero]
      have := (hP _ _ hy').map π
      rwa [map_sub, hπι, sub_zero, hyx] at this
  · cases n with
    | zero =>
      obtain ⟨w, hw⟩ := hvert b
      obtain ⟨U, hU₀, hU⟩ := HasNoFaces.exists_faceZero_preimage (A := C.X e) (z := w)
        (show HasNoFaces (A := C.X e) w from trivial) (hC.sphere e 0)
      refine ⟨0, trivial, ?_⟩
      rw [map_zero, sub_zero]
      refine ⟨(toCycles C e e').app _ U, Subtype.ext ?_, fun j hj => Subtype.ext ?_⟩
      · show SimplicialObject.δ (C.X e') 0 ((C.d e e').app _ U) = b.1
        rw [← app_δ, hU₀, hw]
      · show SimplicialObject.δ (C.X e') j ((C.d e e').app _ U) = 0
        rw [← app_δ, hU j hj, map_zero]
    | succ m =>
      obtain ⟨W, hW, hdW⟩ := hC.horn e e' he m 0 b.1 (cyc b)
        fun j _ => congrArg Subtype.val (hb j)
      let b' : (cyclesObj C e).obj (op ⦋m⦌) := ⟨SimplicialObject.δ (C.X e) 0 W,
        AddSubgroup.mem_iInf.2 fun e'' => hd e'' _ (by
          rw [app_δ, hdW]
          exact congrArg Subtype.val (hb 0))⟩
      have hb' : HasNoFaces (A := cyclesObj C e) b' := by
        cases m with
        | zero => trivial
        | succ r => exact fun l => Subtype.ext (hasNoFaces_δ_zero (A := C.X e) hW l)
      obtain ⟨a, ha, Z, hZ₀, hZ⟩ := hf.surjective b' hb'
      obtain ⟨y, hy₀, hy⟩ := hP m _ (ha.map ι)
      let x : Q _⦋m + 1⦌ := π.app _ y
      refine ⟨x, fun (j : Fin (m + 2)) => ?_, ?_⟩
      · rw [← app_δ_apply]
        by_cases hj : j = 0
        · rw [hj, hy₀, hπι]
        · rw [hy j hj, map_zero]
      have hu : HasNoFaces (A := C.X e) (W - Φ.app _ y - Z.1) := fun (j : Fin (m + 2)) => by
        rw [map_sub, map_sub, ← app_δ]
        by_cases hj : j = 0
        · subst hj
          have h := congrArg Subtype.val hZ₀
          change SimplicialObject.δ (C.X e) 0 Z.1 =
            SimplicialObject.δ (C.X e) 0 W - (f.app _ a).1 at h
          rw [h, hy₀, hΦι, sub_self]
        · rw [hW j hj, hy j hj, map_zero, sub_zero, zero_sub, neg_eq_zero]
          exact congrArg Subtype.val (hZ j hj)
      obtain ⟨U, hU₀, hU⟩ := hu.exists_faceZero_preimage (hC.sphere e _)
      refine ⟨(toCycles C e e').app _ U, Subtype.ext ?_, fun j hj => Subtype.ext ?_⟩
      · show SimplicialObject.δ (C.X e') 0 ((C.d e e').app _ U) = b.1 - (g.app _ x).1
        rw [← app_δ, hU₀, map_sub, map_sub, hdW, hΦπ, cyc Z, sub_zero]
      · show SimplicialObject.δ (C.X e') j ((C.d e e').app _ U) = 0
        rw [← app_δ, hU j hj, map_zero]

end DerivedGeometry
