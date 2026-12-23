/-
Endomorphisms of the sheaves of caps and cups.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CapCrossFunctions
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CrossingBases
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.GeneratorEnd
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientFree
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SingleHom

/-!
# Endomorphisms of the sheaves of caps and cups

The correspondence of a cap is the graph of a map, and its natural functions are constants.  The
sheaves of a cap and of a cup are line bundles on it, so their endomorphisms are numbers, as used
for the adjoints of their kernels by Cautis and Kamnitzer.

## Main results

* `CautisKamnitzer.exists_sub_algebraMap_mem_cap`, `CautisKamnitzer.exists_sub_algebraMap_mem_cup`:
  functions on the correspondence are constants.
* `CautisKamnitzer.exists_eq_smul_id_capSheaf`, `CautisKamnitzer.exists_eq_smul_id_cupSheaf`
* `CautisKamnitzer.exists_eq_smul_id_single_capSheaf`,
  `CautisKamnitzer.exists_eq_smul_id_single_cupSheaf`: the same in the derived category.
* `CautisKamnitzer.isIso_single_capSheaf`, `CautisKamnitzer.isIso_single_cupSheaf`: so there the
  nonzero endomorphisms are invertible.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram

open scoped TensorProduct

namespace CautisKamnitzer

open Chain

variable {N n : ℕ}

section Functions

variable {j : ℕ} {hn : n ≤ N} {hN : n + 2 ≤ N}

/-- **Functions on the correspondence of a cap are constants.** -/
theorem exists_sub_algebraMap_mem_cap (hj : j ≤ n)
    {x : ∀ U : ChartSet n × ChartSet (n + 2), chartOverlap hn U.1 ⊗[ℂ] chartOverlap hN U.2}
    (hx : IsCompatibleFamily hn hN (fun _ _ M L => CapRel j M L) x) :
    ∃ c : ℂ, ∀ U, x U - c • 1 ∈ locusIdeal hn hN (fun _ _ M L => CapRel j M L) U := by
  obtain ⟨v, hv, hval⟩ := exists_pairValue (fun A B _ _ f K L h => h.map hN f) hx
  have hcongr : ∀ {A : Type} [CommRing A] [Algebra ℂ A] (M M' : Chain A N n)
      (L : Chain A N (n + 2)) (h : CapRel j M L) (h' : CapRel j M' L),
      v A M L h = v A M' L h' := by
    intro A _ _ M M' L h h'
    obtain rfl := h.left_unique h' hN
    rfl
  obtain ⟨c, hc, -⟩ := existsUnique_of_natural_cap
    (φ := fun A _ _ L hL => v A (dropPair L hj hN hL) L ((CapRel.iff_eq_dropPair hj hN hL).2 rfl))
    hj hN fun A B _ _ _ _ f L hL hL' =>
      (hcongr _ _ _ _ _).trans
        (hv A B f _ L _ (((CapRel.iff_eq_dropPair hj hN hL).2 rfl).map hN f.toRingHom))
  refine ⟨c, fun U A _ _ φ hφ => ?_⟩
  rw [map_sub, sub_eq_zero, map_smul, map_one, ← Algebra.algebraMap_eq_smul_one,
    hval U A φ _ _ hφ ⟨rfl, rfl⟩, ← hc A _ (hφ.mem hj)]
  exact hcongr _ _ _ _ _

/-- Functions on the correspondence with the longer chain first are constants. -/
theorem exists_sub_algebraMap_mem_cup (hj : j ≤ n)
    {x : ∀ U : ChartSet (n + 2) × ChartSet n, chartOverlap hN U.1 ⊗[ℂ] chartOverlap hn U.2}
    (hx : IsCompatibleFamily hN hn (fun _ _ L M => CapRel j M L) x) :
    ∃ c : ℂ, ∀ U, x U - c • 1 ∈ locusIdeal hN hn (fun _ _ L M => CapRel j M L) U := by
  obtain ⟨v, hv, hval⟩ := exists_pairValue (fun A B _ _ f L M h => h.map hN f) hx
  have hcongr : ∀ {A : Type} [CommRing A] [Algebra ℂ A] (L : Chain A N (n + 2))
      (M M' : Chain A N n) (h : CapRel j M L) (h' : CapRel j M' L),
      v A L M h = v A L M' h' := by
    intro A _ _ L M M' h h'
    obtain rfl := h.left_unique h' hN
    rfl
  obtain ⟨c, hc, -⟩ := existsUnique_of_natural_cap
    (φ := fun A _ _ L hL => v A L (dropPair L hj hN hL) ((CapRel.iff_eq_dropPair hj hN hL).2 rfl))
    hj hN fun A B _ _ _ _ f L hL hL' =>
      (hcongr _ _ _ _ _).trans
        (hv A B f L _ _ (((CapRel.iff_eq_dropPair hj hN hL).2 rfl).map hN f.toRingHom))
  refine ⟨c, fun U A _ _ φ hφ => ?_⟩
  rw [map_sub, sub_eq_zero, map_smul, map_one, ← Algebra.algebraMap_eq_smul_one,
    hval U A φ _ _ hφ ⟨rfl, rfl⟩, ← hc A _ (hφ.mem hj)]
  exact hcongr _ _ _ _ _

end Functions

variable (hn : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ)

/-- The line bundle `E` is free on every intersection of charts. -/
theorem exists_isFreeOn_lineData (i : Fin n) (U : ChartSet n) :
    ∃ g c η, (lineData hn d w i).IsFreeOn U η g c := by
  obtain ⟨c, e, η, hb, he, hc⟩ := exists_isStepBasis_homogeneous hn d w U i.2
  refine ⟨e, c, η, hb.1, he, fun p => ?_, hb.2.1, fun V h => ?_⟩
  · rw [show (lineData hn d w i).exp p - η = -η - -torusWeight d w p from by
      show torusWeight d w p - η = _; ring]
    exact hc p
  · have hV := map_chartRes hn h ▸ hb.map (chartRes hn h).toRingHom
    exact ⟨hV.2.2.2, hV.2.2.1⟩

/-- The dual line bundle is free on every intersection of charts. -/
theorem exists_isFreeOn_dualLineData (i : Fin n) (U : ChartSet n) :
    ∃ g c η, (dualLineData hn d w i).IsFreeOn U η g c := by
  obtain ⟨c, e, η, hb, he, hc⟩ := exists_isStepBasis_homogeneous hn d w U i.2
  refine ⟨c, e, -η, fun v hv => hb.2.2.1 v hv, hc, fun p => ?_,
    (dotProduct_comm e c).trans hb.2.1, fun V h => ?_⟩
  · rw [show (dualLineData hn d w i).exp p - -η = η - torusWeight d w p from by
      show -torusWeight d w p - -η = _; ring]
    exact he p
  · have hV := map_chartRes hn h ▸ hb.map (chartRes hn h).toRingHom
    exact ⟨fun y hy => hV.sub_smul_mem_annihilator hy,
      fun y hy => (dotProduct_comm _ y).trans (hy _ hV.1)⟩

variable (hn₂ : n + 2 ≤ N) (i : Fin (n + 1))

/-- **The endomorphisms of the sheaf of a cap are numbers.** -/
theorem exists_eq_smul_id_capSheaf (φ : capSheaf hn d w hn₂ i ⟶ capSheaf hn d w hn₂ i) :
    ∃ c : ℂ, φ = c • 𝟙 _ := by
  refine exists_eq_smul_id_of_generators (X := (chartDiagram hn d w).prod (chartDiagram hn₂ d w))
    _ (locusIdeal hn hn₂ fun _ _ M L => InCapCorrespondence i M L) (fun U => ?_)
    (fun x _ hx => exists_sub_algebraMap_mem_cap i.is_le (hn := hn) (hN := hn₂) (x := x)
      fun U V h => hx U V h) φ
  obtain ⟨g, c, η, h⟩ := exists_isFreeOn_lineData hn₂ d w i.castSucc U.2
  have h' := h.pullback (GradedRingDiagram.Map.snd (chartDiagram hn d w) (chartDiagram hn₂ d w))
  exact ⟨η, h'.exists_generator_restrictTo
    (locusIdeal hn hn₂ fun _ _ M L => InCapCorrespondence i M L)
    fun h x hx => res_mem_locusIdeal hn hn₂ _ h x hx⟩

/-- **The endomorphisms of the sheaf of a cup are numbers.** -/
theorem exists_eq_smul_id_cupSheaf (φ : cupSheaf hn d w hn₂ i ⟶ cupSheaf hn d w hn₂ i) :
    ∃ c : ℂ, φ = c • 𝟙 _ := by
  refine exists_eq_smul_id_of_generators (X := (chartDiagram hn₂ d w).prod (chartDiagram hn d w))
    _ (locusIdeal hn₂ hn fun _ _ L M => InCapCorrespondence i M L) (fun U => ?_)
    (fun x _ hx => exists_sub_algebraMap_mem_cup i.is_le (hn := hn) (hN := hn₂) (x := x)
      fun U V h => hx U V h) φ
  obtain ⟨g, c, η, h⟩ := exists_isFreeOn_dualLineData hn₂ d w i.succ U.1
  have h' := h.pullback (GradedRingDiagram.Map.fst (chartDiagram hn₂ d w) (chartDiagram hn d w))
  exact ⟨η, h'.exists_generator_restrictTo
    (locusIdeal hn₂ hn fun _ _ L M => InCapCorrespondence i M L)
    fun h x hx => res_mem_locusIdeal hn₂ hn _ h x hx⟩

/-- The endomorphisms of the sheaf of a cap in the derived category are numbers. -/
theorem exists_eq_smul_id_single_capSheaf
    (f : (DerivedCategory.singleFunctor _ 0).obj (capSheaf hn d w hn₂ i) ⟶
      (DerivedCategory.singleFunctor _ 0).obj (capSheaf hn d w hn₂ i)) :
    ∃ c : ℂ, f = c • 𝟙 _ := by
  obtain ⟨g, rfl⟩ := (DerivedCategory.singleFunctor _ 0).map_surjective f
  obtain ⟨c, rfl⟩ := exists_eq_smul_id_capSheaf hn d w hn₂ i g
  exact ⟨c, by rw [Functor.map_smul, CategoryTheory.Functor.map_id]⟩

/-- The endomorphisms of the sheaf of a cup in the derived category are numbers. -/
theorem exists_eq_smul_id_single_cupSheaf
    (f : (DerivedCategory.singleFunctor _ 0).obj (cupSheaf hn d w hn₂ i) ⟶
      (DerivedCategory.singleFunctor _ 0).obj (cupSheaf hn d w hn₂ i)) :
    ∃ c : ℂ, f = c • 𝟙 _ := by
  obtain ⟨g, rfl⟩ := (DerivedCategory.singleFunctor _ 0).map_surjective f
  obtain ⟨c, rfl⟩ := exists_eq_smul_id_cupSheaf hn d w hn₂ i g
  exact ⟨c, by rw [Functor.map_smul, CategoryTheory.Functor.map_id]⟩

/-- The nonzero endomorphisms of the sheaf of a cap in the derived category are invertible. -/
theorem isIso_single_capSheaf
    (f : (DerivedCategory.singleFunctor _ 0).obj (capSheaf hn d w hn₂ i) ⟶
      (DerivedCategory.singleFunctor _ 0).obj (capSheaf hn d w hn₂ i)) (hf : f ≠ 0) : IsIso f :=
  DerivedCategory.isIso_of_single_end
    (isIso_of_forall_eq_smul_id (exists_eq_smul_id_capSheaf hn d w hn₂ i)) f hf

/-- The nonzero endomorphisms of the sheaf of a cup in the derived category are invertible. -/
theorem isIso_single_cupSheaf
    (f : (DerivedCategory.singleFunctor _ 0).obj (cupSheaf hn d w hn₂ i) ⟶
      (DerivedCategory.singleFunctor _ 0).obj (cupSheaf hn d w hn₂ i)) (hf : f ≠ 0) : IsIso f :=
  DerivedCategory.isIso_of_single_end
    (isIso_of_forall_eq_smul_id (exists_eq_smul_id_cupSheaf hn d w hn₂ i)) f hf

end CautisKamnitzer

end
