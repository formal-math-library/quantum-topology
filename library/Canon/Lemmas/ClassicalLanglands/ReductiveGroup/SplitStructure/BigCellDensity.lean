/-
The big cell of a root decomposition is dense.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Density
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.Relation
import Canon.Lemmas.ClassicalLanglands.SquareRoot.RegularCentralizer

/-!
# Density of the big cell

For a connected group with a root decomposition the root vectors and the Lie algebra of the torus
span the Lie algebra, so in every order of the roots that lists each root once the product of the
root subgroups and the torus is dense: the big cell map is injective on functions.

## Main results

* `HopfAlgebra.RootDecomposition.bigCellMap_injective`: the statement.
-/

noncomputable section

open Coalgebra WithConv
open Multiplicative (ofAdd)

universe u

namespace HopfAlgebra

/-- A point of a product of sets is a product. -/
theorem mem_pointProd_cons {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    {M : Set (H →ₐ[k] k)} {l : List (Set (H →ₐ[k] k))} {g : H →ₐ[k] k}
    (h : g ∈ pointProd (M :: l)) :
    ∃ a ∈ M, ∃ b ∈ pointProd l,
      Points.ofAlgHom k H g = Points.ofAlgHom k H a * Points.ofAlgHom k H b := by
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  refine ⟨a, ha, b, hb, Points.toAlgHom_injective ?_⟩
  rw [Points.toAlgHom_ofAlgHom]
  change _ = (toConv (Points.ofAlgHom k H a).toAlgHom *
    toConv (Points.ofAlgHom k H b).toAlgHom).ofConv
  rw [Points.toAlgHom_ofAlgHom, Points.toAlgHom_ofAlgHom]

namespace RootDecomposition

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Type u} [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι Y : Type*}
  [AddCommGroup Y] {R : RootDatum ι X Y} (F : RootDecomposition φ R)

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- A point of a product that starts with root subgroups. -/
theorem exists_of_mem_pointProd_roots [DecidableEq ι] (l : List ι) (hl : l.Nodup)
    (rest : List (Set (H →ₐ[k] k))) {g : H →ₐ[k] k}
    (hg : g ∈ pointProd (l.map (fun i ↦ Set.range fun s : k ↦
      (rootPoint (F.rootCurve i) s).toAlgHom) ++ rest)) :
    ∃ (a : ι → k), ∃ g' ∈ pointProd rest, Points.ofAlgHom k H g =
      (l.map fun i ↦ rootPoint (F.rootCurve i) (a i)).prod * Points.ofAlgHom k H g' := by
  induction l generalizing g with
  | nil => exact ⟨0, g, hg, by simp⟩
  | cons i l ih =>
    rw [List.map_cons, List.cons_append] at hg
    obtain ⟨_, ⟨s, rfl⟩, b, hb, e⟩ := mem_pointProd_cons hg
    obtain ⟨a, g', hg', e'⟩ := ih (List.nodup_cons.1 hl).2 hb
    refine ⟨Function.update a i s, g', hg', ?_⟩
    rw [e, Points.ofAlgHom_toAlgHom, e', List.map_cons, List.prod_cons, Function.update_self,
      mul_assoc, List.map_congr_left (f := fun j ↦ rootPoint (F.rootCurve j) (Function.update a i s j))
        (g := fun j ↦ rootPoint (F.rootCurve j) (a j)) fun j hj ↦ by
        rw [Function.update_of_ne (fun h : j = i ↦ (List.nodup_cons.1 hl).1 (h ▸ hj))]]

omit [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- A point of a product that starts with copies of the torus. -/
theorem exists_of_mem_pointProd_torus (n : ℕ) (rest : List (Set (H →ₐ[k] k))) {g : H →ₐ[k] k}
    (hg : g ∈ pointProd (List.replicate n (Set.range fun t : Multiplicative X →* k ↦
      (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t).toAlgHom) ++ rest)) :
    ∃ t, ∃ g' ∈ pointProd rest, Points.ofAlgHom k H g =
      torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t * Points.ofAlgHom k H g' := by
  induction n generalizing g with
  | zero => exact ⟨1, g, hg, by rw [torusPoint_one, one_mul]⟩
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append] at hg
    obtain ⟨_, ⟨s, rfl⟩, b, hb, e⟩ := mem_pointProd_cons hg
    obtain ⟨t, g', hg', e'⟩ := ih hb
    exact ⟨s * t, g', hg', by
      rw [e, Points.ofAlgHom_toAlgHom, e', torusPoint_mul, mul_assoc]⟩

variable [Module.Free ℤ X] [Module.Finite ℤ X]

omit [CharZero k] [Algebra.FiniteType k H] in
/-- The vectors of the torus are supported on its points. -/
theorem torusLie_mem_pointSpan (l : X →+ k) :
    toConv (PointDerivation.toForm k H (torusLie φ l)) ∈
      pointSpan (Set.range fun t : Multiplicative X →* k ↦
        (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t).toAlgHom) := by
  intro f hf
  have : UniqueSums X :=
    (Module.Free.chooseBasis ℤ X).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
  have : IsDomain (AddMonoidAlgebra k X) := NoZeroDivisors.to_isDomain _
  have : Algebra.FiniteType k (AddMonoidAlgebra k X) :=
    AddMonoidAlgebra.finiteType_iff_fg.2 (AddGroup.fg_iff_addMonoid_fg.1
      (Module.Finite.iff_addGroup_fg.1 inferInstance))
  have h0 : φ f = 0 := OpenOrbit.eq_zero_of_forall_point (k := k) _ fun y ↦ by
    obtain ⟨t, rfl⟩ := (AddMonoidAlgebra.lift k k X).surjective y
    have h := hf _ ⟨t, rfl⟩
    simpa [torusPoint, Points.toAlgHom_ofAlgHom] using h
  rw [ofConv_toConv, toForm_torusLie, h0, map_zero]

variable [Finite ι] [ConnectedSpace (PrimeSpectrum H)]

/-- **The big cell is dense.** -/
theorem bigCellMap_injective (lneg lpos : List ι) (hn : lneg.Nodup) (hp : lpos.Nodup)
    (hmem : ∀ i, i ∈ lneg ↔ i ∉ lpos) :
    Function.Injective (bigCellMap (φ : H →ₐ[k] AddMonoidAlgebra k X) F.rootCurve lneg lpos) := by
  classical
  have := Fintype.ofFinite ι
  set m := bigCellMap (φ : H →ₐ[k] AddMonoidAlgebra k X) F.rootCurve lneg lpos
  refine (injective_iff_map_eq_zero m).2 fun f hf ↦ ?_
  let bX := Module.Free.chooseBasis ℤ X
  let Mr : ι → Set (H →ₐ[k] k) := fun i ↦
    Set.range fun s : k ↦ (rootPoint (F.rootCurve i) s).toAlgHom
  let Mt : Set (H →ₐ[k] k) := Set.range fun t : Multiplicative X →* k ↦
    (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t).toAlgHom
  let tor : List (PointDerivation k H × Set (H →ₐ[k] k)) :=
    Finset.univ.toList.map fun j ↦
      (torusLie φ ((Int.castAddHom k).comp (bX.coord j).toAddMonoidHom), Mt)
  let L : List (PointDerivation k H × Set (H →ₐ[k] k)) :=
    lneg.map (fun i ↦ (F.rootVec i, Mr i)) ++ (tor ++ lpos.map fun i ↦ (F.rootVec i, Mr i))
  have hspan : Submodule.span k (Set.range fun p : Fin L.length ↦ L[p].1) = ⊤ := by
    have hin : ∀ x ∈ L, x.1 ∈ Submodule.span k (Set.range fun p : Fin L.length ↦ L[p].1) := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.1 hx
      exact Submodule.subset_span ⟨⟨p, hp⟩, rfl⟩
    rw [← top_le_iff, ← F.span_eq_top, sup_le_iff, Submodule.span_le]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨l, rfl⟩
      have hl : l = ∑ j, l (bX j) • ((Int.castAddHom k).comp (bX.coord j).toAddMonoidHom) := by
        ext x
        rw [show l x = l (∑ j, bX.repr x j • bX j) by rw [bX.sum_repr], map_sum]
        simp [map_zsmul, mul_comm]
      rw [hl, map_sum]
      refine sum_mem fun j _ ↦ ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (hin (_, Mt) (List.mem_append_right _
        (List.mem_append_left _ (List.mem_map.2 ⟨j, by simp, rfl⟩))))
    · rintro _ ⟨i, rfl⟩
      rcases (em (i ∈ lpos)).symm.imp_left (hmem i).2 with h | h
      · exact hin (_, Mr i) (List.mem_append_left _ (List.mem_map.2 ⟨i, h, rfl⟩))
      · exact hin (_, Mr i) (List.mem_append_right _ (List.mem_append_right _
          (List.mem_map.2 ⟨i, h, rfl⟩)))
  have hM : ∀ (p : Fin L.length) n,
      toConv (PointDerivation.toForm k H L[p].1) ^ n ∈ pointSpan L[p].2 := by
    have hroot : ∀ i n, toConv (PointDerivation.toForm k H (F.rootVec i)) ^ n ∈ pointSpan (Mr i) :=
      fun i n ↦ pow_mem_pointSpan_expPoint (F.rootVec i) _ n
    have hall : ∀ x ∈ L, ∀ n : ℕ,
        toConv (PointDerivation.toForm k H x.1) ^ n ∈ pointSpan x.2 := by
      intro x hx n
      simp only [L, tor, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨i, -, rfl⟩ | ⟨j, -, rfl⟩ | ⟨i, -, rfl⟩
      · exact hroot i n
      · refine pow_mem_pointSpan (M := Mt) ⟨1, ?_⟩ ?_ (torusLie_mem_pointSpan (φ := φ) _) n
        · refine AlgHom.ext fun a ↦ ?_
          change (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X)
            (1 : Multiplicative X →* k)).toAlgHom a = _
          rw [torusPoint_one, Points.toAlgHom_one_apply]
          rfl
        · rintro _ ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, rfl⟩
          exact ⟨s * t, by dsimp only; rw [torusPoint_mul]; rfl⟩
      · exact hroot i n
    exact fun p ↦ hall _ (List.getElem_mem p.2)
  refine eq_zero_of_forall_mem_pointProd (fun p : Fin L.length ↦ L[p].1) hspan
    (fun p ↦ L[p].2) hM (List.finRange L.length) (List.pairwise_lt_finRange _)
    List.mem_finRange fun g hg ↦ ?_
  have hmap : (List.finRange L.length).map (fun p ↦ L[p].2) =
      lneg.map Mr ++ (List.replicate (Finset.univ.toList (α := Module.Free.ChooseBasisIndex ℤ X)).length Mt ++
        lpos.map Mr) := by
    change (List.finRange L.length).map (Prod.snd ∘ L.get) = _
    rw [← List.map_map, ← List.ofFn_eq_map, List.ofFn_get]
    simp [L, tor, Function.comp_def, List.map_const']
  rw [hmap] at hg
  obtain ⟨a, g₁, hg₁, e₁⟩ := F.exists_of_mem_pointProd_roots lneg hn _ hg
  obtain ⟨t, g₂, hg₂, e₂⟩ := exists_of_mem_pointProd_torus (φ := φ) _ _ hg₁
  rw [← List.append_nil (lpos.map Mr)] at hg₂
  obtain ⟨c, g₃, hg₃, e₃⟩ := F.exists_of_mem_pointProd_roots lpos hp _ hg₂
  obtain rfl : g₃ = Bialgebra.counitAlgHom k H := hg₃
  have hone : Points.ofAlgHom k H (Bialgebra.counitAlgHom k H) = 1 :=
    Points.toAlgHom_injective (by
      rw [Points.toAlgHom_ofAlgHom]
      exact AlgHom.ext fun x ↦ rfl)
  rw [e₂, e₃, hone, mul_one, ← mul_assoc] at e₁
  set d : ι → k := fun i ↦ if i ∈ lneg then a i else c i
  have hcell : Points.ofAlgHom k H g = cellPoint φ F.rootCurve lneg lpos t d := by
    rw [e₁, cellPoint, List.map_congr_left (f := fun i ↦ rootPoint (F.rootCurve i) (d i))
      (g := fun i ↦ rootPoint (F.rootCurve i) (a i)) fun i hi ↦ by simp [d, hi],
      List.map_congr_left (f := fun i ↦ rootPoint (F.rootCurve i) (d i))
      (g := fun i ↦ rootPoint (F.rootCurve i) (c i)) fun i hi ↦ by
        rw [show d i = c i from if_neg fun h ↦ (hmem i).1 h hi]]
  have := congrArg (fun p ↦ Points.toAlgHom p f) hcell
  rw [Points.toAlgHom_ofAlgHom, toAlgHom_cellPoint, AlgHom.comp_apply] at this
  rw [this, show bigCellMap _ _ _ _ f = 0 from hf, map_zero]

end RootDecomposition

end HopfAlgebra
