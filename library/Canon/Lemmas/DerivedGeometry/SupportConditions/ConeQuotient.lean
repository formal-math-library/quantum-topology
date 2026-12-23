import Canon.Lemmas.DerivedGeometry.DGModule.CellQuotient
import Canon.Lemmas.DerivedGeometry.DGModule.Cone

/-!
# Cones and shifts of quotients by cells

A quotient by cells shifts to a quotient by cells, and a map of quotients by cells that commutes
strictly with the inclusions and the projections has as cones a quotient by cells.

## Main results

* `DerivedGeometry.SemifreeModule.IsCellQuotient.exists_shift`: shifts;
* `DerivedGeometry.SemifreeModule.IsCellQuotient.exists_cone`: cones.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.SemifreeModule.IsCellQuotient

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

section

variable {L K P : SemifreeModule A} {i : L.toDGModule ⟶ K.toDGModule}
  {q : K.toDGModule ⟶ P.toDGModule} {h : L.basis → K.basis} {e : P.basis → K.basis}
  (hq : IsCellQuotient i q h e)
include hq

/-- The projection is applied coefficient by coefficient. -/
theorem proj_mapRange {τ : A.carrier →+ A.carrier} (x : K.basis →₀ A.carrier) :
    q.toLinearMap (x.mapRange τ (map_zero τ)) =
      (show P.basis →₀ A.carrier from q.toLinearMap x).mapRange τ (map_zero τ) := by
  obtain ⟨a, b, rfl⟩ := hq.exists_decomp x
  rw [Finsupp.mapRange_add (map_add τ),
    ← Finsupp.mapDomain_mapRange _ _ _ (map_zero τ) (map_add τ),
    ← Finsupp.mapDomain_mapRange _ _ _ (map_zero τ) (map_add τ)]
  exact (hq.proj_decomp _ _).trans
    (congrArg (fun y : P.basis →₀ A.carrier => y.mapRange τ (map_zero τ)) (hq.proj_decomp a b).symm)

/-- The inclusion is applied coefficient by coefficient. -/
theorem incl_mapRange {τ : A.carrier →+ A.carrier} (x : L.basis →₀ A.carrier) :
    i.toLinearMap (x.mapRange τ (map_zero τ)) =
      (show K.basis →₀ A.carrier from i.toLinearMap x).mapRange τ (map_zero τ) :=
  (hq.incl_apply _).trans ((Finsupp.mapDomain_mapRange _ _ _ (map_zero τ) (map_add τ)).trans
    (congrArg (fun y : K.basis →₀ A.carrier => y.mapRange τ (map_zero τ)) (hq.incl_apply x).symm))

/-- **Shifts of quotients by cells.** -/
theorem exists_shift (n : ℤ) :
    ∃ (i' : (L.shift n).toDGModule ⟶ (K.shift n).toDGModule)
      (q' : (K.shift n).toDGModule ⟶ (P.shift n).toDGModule),
      IsCellQuotient i' q' h e ∧
        (∀ x : L.basis →₀ A.carrier, i'.toLinearMap x = i.toLinearMap x) ∧
        ∀ x : K.basis →₀ A.carrier, q'.toLinearMap x = q.toLinearMap x := by
  have hδ : ∀ l : L.basis, (K.shift n).differential (h l) =
      Finsupp.mapDomain h ((L.shift n).differential l) := fun l => by
    have hd : K.differential (h l) = Finsupp.mapDomain h (L.differential l) :=
      ((K.d_gen (h l)).symm.trans ((congrArg K.toDGModule.d (hq.map_gen l)).symm.trans
        ((i.map_d _).symm.trans
          ((congrArg i.toLinearMap (L.d_gen l)).trans (hq.incl_apply _)))) :)
    show (n.negOnePow : ℤ) • K.suspend n (K.differential (h l)) =
      Finsupp.mapDomain h ((n.negOnePow : ℤ) • L.suspend n (L.differential l))
    rw [hd]
    refine Eq.trans (congrArg _ ?_) (Finsupp.mapDomain_smul _ _).symm
    exact (Finsupp.mapDomain_mapRange _ _ _ (map_zero _) (map_add _)).symm
  let v : K.basis → (P.shift n).toDGModule.carrier := fun b =>
    show P.basis →₀ A.carrier from q.toLinearMap (K.gen b).val
  have hv : ∀ b, v b ∈ (P.shift n).toDGModule.deg ((K.shift n).degree b) := fun b p => by
    show (show P.basis →₀ A.carrier from q.toLinearMap (K.gen b).val) p ∈
      A.deg (K.degree b + n - (P.degree p + n))
    rw [show K.degree b + n - (P.degree p + n) = K.degree b - P.degree p by ring]
    exact q.map_mem (K.gen_mem b) p
  have hfix : ∀ b, P.suspend n (v b) = v b := fun b => by
    show P.suspend n (q.toLinearMap (K.gen b).val) = q.toLinearMap (K.gen b).val
    refine (hq.proj_mapRange (τ := Twist.twistPow A n) _).symm.trans (congrArg q.toLinearMap ?_)
    exact (Finsupp.mapRange_single (hf := map_zero _) ..).trans (congrArg (Finsupp.single b)
      (by rw [Twist.twistPow_apply n (SetLike.one_mem_graded A.deg), mul_zero, Int.negOnePow_zero,
        Units.val_one, one_smul]))
  have hE : ∀ y : K.basis →₀ A.carrier,
      Finsupp.linearCombination A.carrier v y = q.toLinearMap y := fun y =>
    (K.apply_eq_extend q y).symm
  let q' : (K.shift n).toDGModule ⟶ (P.shift n).toDGModule :=
    (K.shift n).lift v hv fun b => by
      refine Eq.trans ?_ (hE _).symm
      show extendD A (P.shiftDifferential n) (v b) =
        q.toLinearMap ((n.negOnePow : ℤ) • K.suspend n (K.differential b))
      refine (congrArg (extendD A (P.shiftDifferential n)) (hfix b).symm).trans
        ((P.extendD_suspend n _).trans (Eq.trans ?_ (map_zsmul q.toLinearMap _ _).symm))
      refine congrArg (fun y : P.basis →₀ A.carrier => (n.negOnePow : ℤ) • y) ?_
      refine Eq.trans ?_ (hq.proj_mapRange (τ := Twist.twistPow A n) _).symm
      exact congrArg (P.suspend n)
        ((q.map_d _).symm.trans (congrArg q.toLinearMap (K.d_gen b)))
  let i' : (L.shift n).toDGModule ⟶ (K.shift n).toDGModule :=
    mapBasis (M := L.shift n) (M' := K.shift n) h
      (fun l => congrArg (· + n) (hq.degree l)) hδ
  refine ⟨i', q', ?_, fun x => (mapBasis_apply (M := L.shift n) (M' := K.shift n) _ _ _ x).trans
    (hq.incl_apply x).symm, fun x => ((K.shift n).apply_eq_extend q' x).trans ((congrArg
      (fun w => Finsupp.linearCombination A.carrier w x)
      (funext fun b => (K.shift n).lift_gen v hv _ b)).trans (hE x))⟩
  exact
    { injective := hq.injective
      injective_section := hq.injective_section
      range_section := hq.range_section
      degree := fun l => congrArg (· + n) (hq.degree l)
      degree_section := fun p => congrArg (· + n) (hq.degree_section p)
      map_gen := mapBasis_gen (M := L.shift n) (M' := K.shift n) h _ hδ
      proj_incl := fun l => ((K.shift n).lift_gen v hv _ (h l)).trans (hq.proj_incl l)
      proj_gen := fun p => ((K.shift n).lift_gen v hv _ (e p)).trans (hq.proj_gen p) }

end

variable {L₁ K₁ P₁ L₂ K₂ P₂ : SemifreeModule A}
  {i₁ : L₁.toDGModule ⟶ K₁.toDGModule} {q₁ : K₁.toDGModule ⟶ P₁.toDGModule}
  {h₁ : L₁.basis → K₁.basis} {e₁ : P₁.basis → K₁.basis}
  {i₂ : L₂.toDGModule ⟶ K₂.toDGModule} {q₂ : K₂.toDGModule ⟶ P₂.toDGModule}
  {h₂ : L₂.basis → K₂.basis} {e₂ : P₂.basis → K₂.basis}

/-- The inclusion of the cones keeps the differentials of the generators. -/
theorem coneDifferential_map (hq₁ : IsCellQuotient i₁ q₁ h₁ e₁) (hq₂ : IsCellQuotient i₂ q₂ h₂ e₂)
    {fL : L₁.toDGModule ⟶ L₂.toDGModule} {fK : K₁.toDGModule ⟶ K₂.toDGModule}
    (hi : i₁ ≫ fK = fL ≫ i₂) : ∀ c, (cone fK).differential (Sum.map h₂ h₁ c) =
      Finsupp.mapDomain (Sum.map h₂ h₁) ((cone fL).differential c) := by
  let S : L₂.basis ⊕ L₁.basis → K₂.basis ⊕ K₁.basis := Sum.map h₂ h₁
  have hd₁ : ∀ l, K₁.differential (h₁ l) = Finsupp.mapDomain h₁ (L₁.differential l) := fun l =>
    ((K₁.d_gen (h₁ l)).symm.trans ((congrArg K₁.toDGModule.d (hq₁.map_gen l)).symm.trans
      ((i₁.map_d _).symm.trans
        ((congrArg i₁.toLinearMap (L₁.d_gen l)).trans (hq₁.incl_apply _)))) :)
  have hd₂ : ∀ l, K₂.differential (h₂ l) = Finsupp.mapDomain h₂ (L₂.differential l) := fun l =>
    ((K₂.d_gen (h₂ l)).symm.trans ((congrArg K₂.toDGModule.d (hq₂.map_gen l)).symm.trans
      ((i₂.map_d _).symm.trans
        ((congrArg i₂.toLinearMap (L₂.d_gen l)).trans (hq₂.incl_apply _)))) :)
  rintro (l | l)
  · show Finsupp.mapDomain Sum.inl (K₂.differential (h₂ l)) =
      Finsupp.mapDomain S (Finsupp.mapDomain Sum.inl (L₂.differential l))
    rw [hd₂, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    rfl
  · show Finsupp.mapDomain Sum.inl (genValue fK (h₁ l)) -
        coneShift (K₁.differential (h₁ l)) =
      Finsupp.mapDomain S (Finsupp.mapDomain Sum.inl (genValue fL l) -
        coneShift (L₁.differential l))
    have hgen : genValue fK (h₁ l) = Finsupp.mapDomain h₂ (genValue fL l) :=
      ((congrArg fK.toLinearMap (hq₁.map_gen l)).symm.trans
        ((congrArg (fun t : L₁.toDGModule ⟶ K₂.toDGModule => t.toLinearMap (L₁.gen l).val)
          hi).trans (hq₂.incl_apply _)) :)
    rw [Finsupp.mapDomain_sub, hgen, hd₁, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    refine congrArg (_ - ·) ?_
    show Finsupp.mapDomain Sum.inr ((Finsupp.mapDomain h₁ (L₁.differential l)).mapRange
        (Twist.twist A) (map_zero _)) = Finsupp.mapDomain S
      (Finsupp.mapDomain Sum.inr ((L₁.differential l).mapRange (Twist.twist A) (map_zero _)))
    rw [← Finsupp.mapDomain_mapRange _ _ _ (map_zero _) (map_add _), ← Finsupp.mapDomain_comp,
      ← Finsupp.mapDomain_comp]
    rfl

variable (q₁ q₂) in
/-- The values of the projection of the cones. -/
noncomputable def coneProjValue : K₂.basis ⊕ K₁.basis → (P₂.basis ⊕ P₁.basis →₀ A.carrier) :=
  Sum.elim (fun b => Finsupp.mapDomain Sum.inl
      (show P₂.basis →₀ A.carrier from q₂.toLinearMap (K₂.gen b).val))
    fun b => Finsupp.mapDomain Sum.inr
      (show P₁.basis →₀ A.carrier from q₁.toLinearMap (K₁.gen b).val)

/-- The projection on the target's generators. -/
theorem linearCombination_coneProjValue_inl (y : K₂.basis →₀ A.carrier) :
    Finsupp.linearCombination A.carrier (coneProjValue q₁ q₂) (Finsupp.mapDomain Sum.inl y) =
      Finsupp.mapDomain Sum.inl (show P₂.basis →₀ A.carrier from q₂.toLinearMap y) := by
  let v := coneProjValue q₁ q₂
  refine (Finsupp.linearCombination_mapDomain A.carrier Sum.inl y).trans ?_
  exact LinearMap.congr_fun (f := Finsupp.linearCombination A.carrier (v ∘ Sum.inl))
    (g := (Finsupp.lmapDomain A.carrier A.carrier Sum.inl).comp (combMap q₂))
    (Finsupp.lhom_ext' fun b => LinearMap.ext_ring
      ((Finsupp.linearCombination_single A.carrier (v := v ∘ Sum.inl) 1 b).trans
        (one_smul _ _))) y

/-- The projection on the shifted generators. -/
theorem linearCombination_coneProjValue_coneShift (hq₁ : IsCellQuotient i₁ q₁ h₁ e₁)
    (y : K₁.basis →₀ A.carrier) :
    Finsupp.linearCombination A.carrier (coneProjValue q₁ q₂) (coneShift (N := K₂) y) =
      coneShift (N := P₂) (show P₁.basis →₀ A.carrier from q₁.toLinearMap y) := by
  let v := coneProjValue q₁ q₂
  refine (Finsupp.linearCombination_mapDomain A.carrier Sum.inr _).trans ?_
  refine (LinearMap.congr_fun (f := Finsupp.linearCombination A.carrier (v ∘ Sum.inr))
    (g := (Finsupp.lmapDomain A.carrier A.carrier Sum.inr).comp (combMap q₁))
    (Finsupp.lhom_ext' fun b => LinearMap.ext_ring
      ((Finsupp.linearCombination_single A.carrier (v := v ∘ Sum.inr) 1 b).trans
        (one_smul _ _))) _).trans ?_
  exact congrArg (Finsupp.mapDomain Sum.inr) (hq₁.proj_mapRange (τ := Twist.twist A) y)

/-- The projection commutes with the differentials. -/
theorem d_coneProjValue (hq₁ : IsCellQuotient i₁ q₁ h₁ e₁)
    {fK : K₁.toDGModule ⟶ K₂.toDGModule} {fP : P₁.toDGModule ⟶ P₂.toDGModule}
    (hp : fK ≫ q₂ = q₁ ≫ fP) : ∀ c, (cone fP).toDGModule.d (coneProjValue q₁ q₂ c) =
      Finsupp.linearCombination A.carrier (coneProjValue q₁ q₂) ((cone fK).differential c) := by
  let v := coneProjValue q₁ q₂
  have hfix : ∀ b, coneShift (N := P₂) (show P₁.basis →₀ A.carrier from
      q₁.toLinearMap (K₁.gen b).val) = v (.inr b) := fun b => by
    refine congrArg (Finsupp.mapDomain Sum.inr) ?_
    refine (hq₁.proj_mapRange (τ := Twist.twist A) _).symm.trans (congrArg q₁.toLinearMap ?_)
    exact (Finsupp.mapRange_single (hf := map_zero _) ..).trans (congrArg (Finsupp.single b)
      (by rw [Twist.twist_apply (SetLike.one_mem_graded A.deg), Int.negOnePow_zero,
        Units.val_one, one_smul]))
  rintro (b | b)
  · show extendD A (coneDifferential fP) (v (.inl b)) =
      Finsupp.linearCombination A.carrier v (Finsupp.mapDomain Sum.inl (K₂.differential b))
    refine ((extendD_mapDomain (A := A) Sum.inl P₂.differential (coneDifferential fP)
      (fun _ => rfl) _).trans (congrArg (Finsupp.mapDomain Sum.inl) ?_)).trans (linearCombination_coneProjValue_inl _).symm
    exact ((q₂.map_d _).symm.trans (congrArg q₂.toLinearMap (K₂.d_gen b)) :)
  · show extendD A (coneDifferential fP) (v (.inr b)) = Finsupp.linearCombination A.carrier v
      (Finsupp.mapDomain Sum.inl (genValue fK b) - coneShift (K₁.differential b))
    rw [map_sub, linearCombination_coneProjValue_inl,
      linearCombination_coneProjValue_coneShift hq₁, ← hfix, extendD_coneShift]
    refine congrArg₂ (· - ·) (congrArg (Finsupp.mapDomain Sum.inl) ?_)
      (congrArg coneShift ((q₁.map_d _).symm.trans (congrArg q₁.toLinearMap (K₁.d_gen b)) :))
    exact congrArg (fun t : K₁.toDGModule ⟶ P₂.toDGModule => t.toLinearMap (K₁.gen b).val)
      hp.symm

/-- **Cones of a map of quotients by cells.** -/
theorem exists_cone (hq₁ : IsCellQuotient i₁ q₁ h₁ e₁) (hq₂ : IsCellQuotient i₂ q₂ h₂ e₂)
    (fL : L₁.toDGModule ⟶ L₂.toDGModule) (fK : K₁.toDGModule ⟶ K₂.toDGModule)
    (fP : P₁.toDGModule ⟶ P₂.toDGModule) (hi : i₁ ≫ fK = fL ≫ i₂) (hp : fK ≫ q₂ = q₁ ≫ fP) :
    ∃ (I : (cone fL).toDGModule ⟶ (cone fK).toDGModule)
      (Q : (cone fK).toDGModule ⟶ (cone fP).toDGModule),
      IsCellQuotient I Q (Sum.map h₂ h₁) (Sum.map e₂ e₁) := by
  let v : (cone fK).basis → (cone fP).toDGModule.carrier := coneProjValue q₁ q₂
  have hdeg : ∀ c, (cone fK).degree (Sum.map h₂ h₁ c) = (cone fL).degree c := by
    rintro (l | l)
    · exact hq₂.degree l
    · exact congrArg (· + 1) (hq₁.degree l)
  have hv : ∀ c, v c ∈ (cone fP).toDGModule.deg ((cone fK).degree c) := by
    rintro (b | b) (p | p)
    · show (Finsupp.mapDomain Sum.inl
        (show P₂.basis →₀ A.carrier from q₂.toLinearMap (K₂.gen b).val)) (Sum.inl p) ∈
          A.deg (K₂.degree b - P₂.degree p)
      rw [Finsupp.mapDomain_apply Sum.inl_injective]
      exact q₂.map_mem (K₂.gen_mem b) p
    · show (Finsupp.mapDomain Sum.inl
        (show P₂.basis →₀ A.carrier from q₂.toLinearMap (K₂.gen b).val)) (Sum.inr p) ∈ A.deg _
      rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
      exact zero_mem _
    · show (Finsupp.mapDomain Sum.inr
        (show P₁.basis →₀ A.carrier from q₁.toLinearMap (K₁.gen b).val)) (Sum.inl p) ∈ A.deg _
      rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
      exact zero_mem _
    · show (Finsupp.mapDomain Sum.inr
        (show P₁.basis →₀ A.carrier from q₁.toLinearMap (K₁.gen b).val)) (Sum.inr p) ∈
          A.deg (K₁.degree b + 1 - (P₁.degree p + 1))
      rw [Finsupp.mapDomain_apply Sum.inr_injective,
        show K₁.degree b + 1 - (P₁.degree p + 1) = K₁.degree b - P₁.degree p by ring]
      exact q₁.map_mem (K₁.gen_mem b) p
  have hrange : Set.range (Sum.map e₂ e₁) = (Set.range (Sum.map h₂ h₁))ᶜ := by
    ext c
    rcases c with b | b
    · simpa [Sum.exists] using Set.ext_iff.1 hq₂.range_section b
    · simpa [Sum.exists] using Set.ext_iff.1 hq₁.range_section b
  have hincl : ∀ c, v (Sum.map h₂ h₁ c) = 0 := by
    rintro (l | l)
    · exact (congrArg (Finsupp.mapDomain Sum.inl) (hq₂.proj_incl l)).trans Finsupp.mapDomain_zero
    · exact (congrArg (Finsupp.mapDomain Sum.inr) (hq₁.proj_incl l)).trans Finsupp.mapDomain_zero
  have hgen : ∀ c, v (Sum.map e₂ e₁ c) = Finsupp.single c 1 := by
    rintro (p | p)
    · exact (congrArg (Finsupp.mapDomain Sum.inl) (hq₂.proj_gen p)).trans Finsupp.mapDomain_single
    · exact (congrArg (Finsupp.mapDomain Sum.inr) (hq₁.proj_gen p)).trans Finsupp.mapDomain_single
  have hsec : ∀ c, (cone fK).degree (Sum.map e₂ e₁ c) = (cone fP).degree c := by
    rintro (p | p)
    · exact hq₂.degree_section p
    · exact congrArg (· + 1) (hq₁.degree_section p)
  have hdv : ∀ c, (cone fP).toDGModule.d (v c) =
      (cone fK).extend (cone fP).toDGModule v ((cone fK).differential c) := fun c =>
    d_coneProjValue hq₁ hp c
  let Q := (cone fK).lift v hv hdv
  have hQ : ∀ c, Q.toLinearMap ((cone fK).gen c).val = v c := fun c =>
    (cone fK).lift_gen v hv _ c
  exact ⟨mapBasis (M := cone fL) (M' := cone fK) _ hdeg (coneDifferential_map hq₁ hq₂ hi), Q,
    { injective := hq₂.injective.sumMap hq₁.injective
      injective_section := hq₂.injective_section.sumMap hq₁.injective_section
      range_section := hrange
      degree := hdeg
      degree_section := hsec
      map_gen := mapBasis_gen (M := cone fL) (M' := cone fK) _ hdeg _
      proj_incl := fun c => (hQ _).trans (hincl c)
      proj_gen := fun c => (hQ _).trans (hgen c) }⟩

end DerivedGeometry.SemifreeModule.IsCellQuotient
