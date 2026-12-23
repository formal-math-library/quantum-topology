/-
Cubes with three coordinates one of whose faces retracts onto a point: chain endomorphisms.
-/
import Canon.Lemmas.BarNatan.ConeRigid
import Canon.Lemmas.BarNatan.CubeRigid
import Canon.Lemmas.BarNatan.CubeZigzag

/-!
# Chain endomorphisms of a cube one of whose faces retracts onto a point

Let `e` be a commutative cube with three coordinates one of whose faces, where the last
coordinate is constant, carries the data of invariance under the second Reidemeister move
(`BarNatan.CubeRetractTwo`), with an object `W`.  The formal complex of the cube is then
homotopy equivalent to the cone, shifted, of a chain map between the complex of `W` and the
formal complex of the opposite face.  Suppose that `W` and the four vertices of the opposite
face have no endomorphisms but the integer multiples of the identity, that there is no
nonzero morphism between two of these five objects in the same degree, and that the edges of
the opposite face and one component of the chain map have no torsion.  Then every chain
endomorphism of the formal complex of the cube is homotopic to an integer multiple of the
identity: `BarNatan.exists_homotopy_zsmul_id_of_retractTwo` when the face is the one where
the last coordinate is `0`, `BarNatan.exists_homotopy_zsmul_id_of_retractTwo'` when it is the
one where the last coordinate is `1`.
-/

open CategoryTheory CochainComplex

namespace BarNatan

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The vertex of height `0` of a cube with two coordinates is the vertex `00`. -/
theorem eq_of_cubeHeight_eq_zero :
    ∀ t : Fin 2 → Bool, cubeHeight t = 0 → t = ![false, false] := by
  decide

/-- The vertex of height `2` of a cube with two coordinates is the vertex `11`. -/
theorem eq_of_cubeHeight_eq_two :
    ∀ t : Fin 2 → Bool, cubeHeight t = 2 → t = ![true, true] := by
  decide

section Three

variable {X : (Fin 3 → Bool) → C} {e : ∀ s s', X s ⟶ X s'} (he : IsCommCube e) {W : C}

/-- **Chain endomorphisms of a cube whose first face retracts onto a point.**  Let `e` be a
commutative cube with three coordinates whose face where the last coordinate is `0` carries
the data of invariance under the second Reidemeister move, with the object `W`.  Suppose that
every endomorphism of `W` and of a vertex of the face where the last coordinate is `1` is an
integer multiple of the identity, that there is no nonzero morphism between two different
vertices of the same height of that face, nor between `W` and its lowest vertex, and that no
nonzero integer multiple of an edge of that face, or of one of the two inclusions of `W`
followed by the edge that changes the last coordinate, is zero.  Then every chain endomorphism
of the formal complex of the cube is homotopic to an integer multiple of the identity. -/
theorem exists_homotopy_zsmul_id_of_retractTwo
    (D : CubeRetractTwo (X := fun t => X (cubeSnoc t false))
      (fun t t' => e (cubeSnoc t false) (cubeSnoc t' false)) W)
    (hW : ∀ f : W ⟶ W, ∃ n : ℤ, f = n • 𝟙 W)
    (hX : ∀ t (f : X (cubeSnoc t true) ⟶ X (cubeSnoc t true)), ∃ n : ℤ, f = n • 𝟙 _)
    (h0 : ∀ t t' : Fin 2 → Bool, t ≠ t' → cubeHeight t = cubeHeight t' →
      ∀ f : X (cubeSnoc t true) ⟶ X (cubeSnoc t' true), f = 0)
    (hW₁ : ∀ f : W ⟶ X (cubeSnoc ![false, false] true), f = 0)
    (hW₂ : ∀ f : X (cubeSnoc ![false, false] true) ⟶ W, f = 0)
    (ht : ∀ t t' : Fin 2 → Bool, IsCubeEdge t t' →
      ∀ n : ℤ, n • e (cubeSnoc t true) (cubeSnoc t' true) = 0 → n = 0)
    (hχ : (∀ n : ℤ, n • (D.F₀₁ ≫
        e (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true)) = 0 → n = 0) ∨
      ∀ n : ℤ, n • (D.F₁₀ ≫
        e (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true)) = 0 → n = 0)
    (lo : LinearOrder (Fin 3)) (so : LinearOrder (Fin 3 → Bool)) (shift : ℤ)
    (φ : cubeComplex e he lo so shift ⟶ cubeComplex e he lo so shift) :
    ∃ n : ℤ, Nonempty (Homotopy φ (n • 𝟙 _)) := by
  have : Limits.HasZeroObject (Mat_ C) := Limits.hasZeroObject_of_hasFiniteBiproducts _
  obtain ⟨shift₀, rfl⟩ : ∃ shift₀, shift = shift₀ + 1 :=
    ⟨shift - 1, (sub_add_cancel _ _).symm⟩
  have he₀ : IsCommCube (X := fun _ : Fin 0 → Bool => W) (fun _ _ => 𝟙 W) :=
    fun _ _ _ _ _ _ _ _ => rfl
  let so₀ : LinearOrder (Fin 0 → Bool) :=
    LinearOrder.lift' (fun _ => (0 : ℕ)) (Function.injective_of_subsingleton _)
  let so₂ : LinearOrder (Fin 2 → Bool) :=
    LinearOrder.lift' (Fintype.equivFin (Fin 2 → Bool)) (Equiv.injective _)
  let E := D.homotopyEquiv he₀ (he.face false) inferInstance so₀ shift₀ so₂ ![]
  obtain ⟨E₁⟩ :=
    nonempty_homotopyEquiv_cubeComplex_cone he lo so inferInstance so₂ (shift₀ + 1)
  obtain ⟨E₂, -⟩ := mappingCone.homotopyEquivalences_map_comp_left E.hom
    (cubeFaceMap he inferInstance so₂ (shift₀ + 1)) ⟨E, rfl⟩
  obtain ⟨E₃⟩ := nonempty_homotopyEquiv_shift ⟨E₂⟩ (-1)
  have key : ∀ Ψ : mappingCone (E.hom ≫ cubeFaceMap he inferInstance so₂ (shift₀ + 1)) ⟶
      mappingCone (E.hom ≫ cubeFaceMap he inferInstance so₂ (shift₀ + 1)),
      ∃ n : ℤ, Ψ = n • 𝟙 _ := by
    refine mappingCone.exists_eq_zsmul_id_of_rigid _ (fun p q hpq f => ?_)
      (fun p q hpq f => ?_) ?_ ?_ (fun n hn => ?_)
    · refine eq_zero_of_forall_entry_eq_zero (X := fun t => X (cubeSnoc t true))
        (Y := fun _ : Fin 0 → Bool => W) so₂ (shift₀ + 1) p so₀ shift₀ q
        (fun s hs t ht g => ?_) f
      have hs' := (mem_cubeLayer_iff s _ _).1 hs
      have ht' := (mem_cubeLayer_of_isEmpty t shift₀ q).1 ht
      obtain rfl := eq_of_cubeHeight_eq_zero s (by omega)
      exact hW₂ g
    · refine eq_zero_of_forall_entry_eq_zero (X := fun _ : Fin 0 → Bool => W)
        (Y := fun t => X (cubeSnoc t true)) so₀ shift₀ q so₂ (shift₀ + 1) p
        (fun t ht s hs g => ?_) f
      have hs' := (mem_cubeLayer_iff s _ _).1 hs
      have ht' := (mem_cubeLayer_of_isEmpty t shift₀ q).1 ht
      obtain rfl := eq_of_cubeHeight_eq_zero s (by omega)
      exact hW₁ g
    · exact exists_eq_zsmul_id_cubeComplex he₀ inferInstance so₀ shift₀ (fun _ f => hW f)
        (fun s t hst => absurd (Subsingleton.elim s t) hst)
        (fun s s' h => absurd h (not_isCubeEdge_of_isEmpty s s'))
    · exact exists_eq_zsmul_id_cubeComplex (he.face true) inferInstance so₂ (shift₀ + 1) hX h0
        ht
    · have hm : ∃ m : ∀ (s : Fin 0 → Bool) (t : Fin 2 → Bool), W ⟶ X (cubeSnoc t false),
          m = cubeFromPoint (X₀ := fun _ : Fin 0 → Bool => W) ![] D.inclusion := ⟨_, rfl⟩
      obtain ⟨m, hm⟩ := hm
      have h0 : n • (cubeMatrix m so₀ shift₀ (-shift₀) so₂ (shift₀ + 1) (-shift₀) ≫
          cubeObjMap (X := fun t => X (cubeSnoc t false))
            (fun t => e (cubeSnoc t false) (cubeSnoc t true)) so₂ (shift₀ + 1) (-shift₀)) = 0 :=
        hm ▸ HomologicalComplex.congr_hom hn (-shift₀)
      have h1 : cubeMatrix (fun s t => n • (m s t ≫ e (cubeSnoc t false) (cubeSnoc t true)))
            so₀ shift₀ (-shift₀) so₂ (shift₀ + 1) (-shift₀) =
          cubeMatrix (fun s t => 0) so₀ shift₀ (-shift₀) so₂ (shift₀ + 1) (-shift₀) :=
        ((cubeMatrix_zsmul n _ so₀ shift₀ (-shift₀) so₂ (shift₀ + 1) (-shift₀)).symm.trans
          (congrArg (n • ·) (cubeMatrix_comp_cubeObjMap m
            (fun t => e (cubeSnoc t false) (cubeSnoc t true)) so₀ shift₀ (-shift₀) so₂
            (shift₀ + 1) (-shift₀)).symm)).trans h0
      have h2 : ∀ t : Fin 2 → Bool, cubeHeight t = 1 →
          n • (D.inclusion t ≫ e (cubeSnoc t false) (cubeSnoc t true)) = 0 := fun t ht => by
        have h3 := eq_of_cubeMatrix_eq h1 (s := ![])
          ((mem_cubeLayer_of_isEmpty _ shift₀ (-shift₀)).2 (neg_add_cancel shift₀)) (t := t)
          ((mem_cubeLayer_iff t _ _).2 (by rw [ht]; push_cast; ring))
        rwa [hm, cubeFromPoint_self] at h3
      rcases hχ with h | h
      · refine h n ((congrArg (fun x => n • (x ≫ _)) ?_).trans (h2 ![false, true] (by decide)))
        unfold CubeRetractTwo.inclusion
        rw [cubeCol_self, cubeCol_of_ne _ (by decide), add_zero]
      · refine h n ((congrArg (fun x => n • (x ≫ _)) ?_).trans (h2 ![true, false] (by decide)))
        unfold CubeRetractTwo.inclusion
        rw [cubeCol_of_ne _ (by decide), cubeCol_self, zero_add]
  refine exists_homotopy_zsmul_id_of_homotopyEquiv (E₁.trans E₃.symm) (fun Φ => ?_) φ
  obtain ⟨n, hn⟩ := exists_eq_zsmul_id_shift key (-1) Φ
  exact ⟨n, ⟨Homotopy.ofEq hn⟩⟩

/-- **Chain endomorphisms of a cube whose second face retracts onto a point.**  Let `e` be a
commutative cube with three coordinates whose face where the last coordinate is `1` carries
the data of invariance under the second Reidemeister move, with the object `W`.  Suppose that
every endomorphism of `W` and of a vertex of the face where the last coordinate is `0` is an
integer multiple of the identity, that there is no nonzero morphism between two different
vertices of the same height of that face, nor between `W` and its highest vertex, and that no
nonzero integer multiple of an edge of that face, or of one of the two edges that change the
last coordinate followed by the retraction onto `W`, is zero.  Then every chain endomorphism
of the formal complex of the cube is homotopic to an integer multiple of the identity. -/
theorem exists_homotopy_zsmul_id_of_retractTwo'
    (D : CubeRetractTwo (X := fun t => X (cubeSnoc t true))
      (fun t t' => e (cubeSnoc t true) (cubeSnoc t' true)) W)
    (hW : ∀ f : W ⟶ W, ∃ n : ℤ, f = n • 𝟙 W)
    (hX : ∀ t (f : X (cubeSnoc t false) ⟶ X (cubeSnoc t false)), ∃ n : ℤ, f = n • 𝟙 _)
    (h0 : ∀ t t' : Fin 2 → Bool, t ≠ t' → cubeHeight t = cubeHeight t' →
      ∀ f : X (cubeSnoc t false) ⟶ X (cubeSnoc t' false), f = 0)
    (hW₁ : ∀ f : W ⟶ X (cubeSnoc ![true, true] false), f = 0)
    (hW₂ : ∀ f : X (cubeSnoc ![true, true] false) ⟶ W, f = 0)
    (ht : ∀ t t' : Fin 2 → Bool, IsCubeEdge t t' →
      ∀ n : ℤ, n • e (cubeSnoc t false) (cubeSnoc t' false) = 0 → n = 0)
    (hχ : (∀ n : ℤ, n • (e (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true) ≫
        D.G₀₁) = 0 → n = 0) ∨
      ∀ n : ℤ, n • (e (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true) ≫
        D.G₁₀) = 0 → n = 0)
    (lo : LinearOrder (Fin 3)) (so : LinearOrder (Fin 3 → Bool)) (shift : ℤ)
    (φ : cubeComplex e he lo so shift ⟶ cubeComplex e he lo so shift) :
    ∃ n : ℤ, Nonempty (Homotopy φ (n • 𝟙 _)) := by
  have : Limits.HasZeroObject (Mat_ C) := Limits.hasZeroObject_of_hasFiniteBiproducts _
  obtain ⟨shift₀, rfl⟩ : ∃ shift₀, shift = shift₀ + 1 :=
    ⟨shift - 1, (sub_add_cancel _ _).symm⟩
  have he₀ : IsCommCube (X := fun _ : Fin 0 → Bool => W) (fun _ _ => 𝟙 W) :=
    fun _ _ _ _ _ _ _ _ => rfl
  let so₀ : LinearOrder (Fin 0 → Bool) :=
    LinearOrder.lift' (fun _ => (0 : ℕ)) (Function.injective_of_subsingleton _)
  let so₂ : LinearOrder (Fin 2 → Bool) :=
    LinearOrder.lift' (Fintype.equivFin (Fin 2 → Bool)) (Equiv.injective _)
  let E := D.homotopyEquiv he₀ (he.face true) inferInstance so₀ shift₀ so₂ ![]
  obtain ⟨E₁⟩ :=
    nonempty_homotopyEquiv_cubeComplex_cone he lo so inferInstance so₂ (shift₀ + 1)
  obtain ⟨E₂, -⟩ := mappingCone.homotopyEquivalences_map_comp_right
    (cubeFaceMap he inferInstance so₂ (shift₀ + 1)) E.inv ⟨E.symm, rfl⟩
  obtain ⟨E₃⟩ := nonempty_homotopyEquiv_shift ⟨E₂⟩ (-1)
  have key : ∀ Ψ : mappingCone (cubeFaceMap he inferInstance so₂ (shift₀ + 1) ≫ E.inv) ⟶
      mappingCone (cubeFaceMap he inferInstance so₂ (shift₀ + 1) ≫ E.inv),
      ∃ n : ℤ, Ψ = n • 𝟙 _ := by
    refine mappingCone.exists_eq_zsmul_id_of_rigid _ (fun p q hpq f => ?_)
      (fun p q hpq f => ?_) ?_ ?_ (fun n hn => ?_)
    · refine eq_zero_of_forall_entry_eq_zero (X := fun _ : Fin 0 → Bool => W)
        (Y := fun t => X (cubeSnoc t false)) so₀ shift₀ p so₂ (shift₀ + 1) q
        (fun t ht s hs g => ?_) f
      have hs' := (mem_cubeLayer_iff s _ _).1 hs
      have ht' := (mem_cubeLayer_of_isEmpty t shift₀ p).1 ht
      obtain rfl := eq_of_cubeHeight_eq_two s (by omega)
      exact hW₁ g
    · refine eq_zero_of_forall_entry_eq_zero (X := fun t => X (cubeSnoc t false))
        (Y := fun _ : Fin 0 → Bool => W) so₂ (shift₀ + 1) q so₀ shift₀ p
        (fun s hs t ht g => ?_) f
      have hs' := (mem_cubeLayer_iff s _ _).1 hs
      have ht' := (mem_cubeLayer_of_isEmpty t shift₀ p).1 ht
      obtain rfl := eq_of_cubeHeight_eq_two s (by omega)
      exact hW₂ g
    · exact exists_eq_zsmul_id_cubeComplex (he.face false) inferInstance so₂ (shift₀ + 1) hX h0
        ht
    · exact exists_eq_zsmul_id_cubeComplex he₀ inferInstance so₀ shift₀ (fun _ f => hW f)
        (fun s t hst => absurd (Subsingleton.elim s t) hst)
        (fun s s' h => absurd h (not_isCubeEdge_of_isEmpty s s'))
    · have hm : ∃ m : ∀ (t : Fin 2 → Bool) (s : Fin 0 → Bool), X (cubeSnoc t true) ⟶ W,
          m = cubeToPoint (X₀ := fun _ : Fin 0 → Bool => W) ![] D.retraction := ⟨_, rfl⟩
      obtain ⟨m, hm⟩ := hm
      have h0 : n • (cubeObjMap (X := fun t => X (cubeSnoc t false))
          (fun t => e (cubeSnoc t false) (cubeSnoc t true)) so₂ (shift₀ + 1) (-shift₀) ≫
          cubeMatrix m so₂ (shift₀ + 1) (-shift₀) so₀ shift₀ (-shift₀)) = 0 :=
        hm ▸ HomologicalComplex.congr_hom hn (-shift₀)
      have h1 : cubeMatrix (fun t s => n • (e (cubeSnoc t false) (cubeSnoc t true) ≫ m t s))
            so₂ (shift₀ + 1) (-shift₀) so₀ shift₀ (-shift₀) =
          cubeMatrix (fun t s => 0) so₂ (shift₀ + 1) (-shift₀) so₀ shift₀ (-shift₀) :=
        ((cubeMatrix_zsmul n _ so₂ (shift₀ + 1) (-shift₀) so₀ shift₀ (-shift₀)).symm.trans
          (congrArg (n • ·) (cubeObjMap_comp_cubeMatrix (X := fun t => X (cubeSnoc t false))
            (fun t => e (cubeSnoc t false) (cubeSnoc t true)) m so₂ (shift₀ + 1) (-shift₀) so₀
            shift₀ (-shift₀)).symm)).trans h0
      have h2 : ∀ t : Fin 2 → Bool, cubeHeight t = 1 →
          n • (e (cubeSnoc t false) (cubeSnoc t true) ≫ D.retraction t) = 0 := fun t ht => by
        have h3 := eq_of_cubeMatrix_eq h1 (s := t)
          ((mem_cubeLayer_iff t _ _).2 (by rw [ht]; push_cast; ring)) (t := ![])
          ((mem_cubeLayer_of_isEmpty _ shift₀ (-shift₀)).2 (neg_add_cancel shift₀))
        rwa [hm, cubeToPoint_self] at h3
      rcases hχ with h | h
      · refine h n ((congrArg (fun x => n • (_ ≫ x)) ?_).trans (h2 ![false, true] (by decide)))
        unfold CubeRetractTwo.retraction
        rw [cubeRow_self, cubeRow_of_ne _ (by decide), add_zero]
      · refine h n ((congrArg (fun x => n • (_ ≫ x)) ?_).trans (h2 ![true, false] (by decide)))
        unfold CubeRetractTwo.retraction
        rw [cubeRow_of_ne _ (by decide), cubeRow_self, zero_add]
  refine exists_homotopy_zsmul_id_of_homotopyEquiv (E₁.trans E₃) (fun Φ => ?_) φ
  obtain ⟨n, hn⟩ := exists_eq_zsmul_id_shift key (-1) Φ
  exact ⟨n, ⟨Homotopy.ofEq hn⟩⟩

end Three

end BarNatan
