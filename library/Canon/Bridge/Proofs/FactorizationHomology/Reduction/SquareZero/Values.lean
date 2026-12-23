/-
The sides of the values of a cocone of a square-zero extension at families of half planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.ValComparison
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SquareZero.Tensor

/-!
# Sides of values

The values of a cocone with coherent comparisons are made of tensor products and units.  So when
the labels sent to a target are pairs on given sides, at most one of them on the side of `M`, the
value at the target is a pair on the side of `M` if one of them is and on the side of `A` if not.

* `SquareZero.OnSide`: a pair is on a side.
* `SquareZero.onSide_tensor`: products of pairs on sides.
* `SquareZero.onSide_value`: the sides of the values.
-/

open CategoryTheory Limits MonoidalCategory MonoidalRightAction Canon
open ZeroObject

noncomputable section

namespace FactorizationHomology.Bridge.SquareZero

universe w

variable {k : Type w} [CommRing k] {A M : Pr.{w, w, w+1} k}

/-- The pair is on the side: its other part is zero. -/
def OnSide (b : Bool) (X : SquareZero A M) : Prop :=
  match b with
  | false => IsZero X.snd
  | true => IsZero X.fst

theorem OnSide.of_iso {b : Bool} {X Y : SquareZero A M} (h : OnSide b X) (e : Y ≅ X) :
    OnSide b Y := by
  cases b with
  | false => exact IsZero.of_iso h ((sndFunctor A M).mapIso e)
  | true => exact IsZero.of_iso h ((fstFunctor A M).mapIso e)

variable [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [Pr.IsTensorCategory k A]
  [MonoidalRightAction A.carrier M.carrier] [Pr.IsRightModuleCategory k A M]

omit [BraidedCategory A.carrier] in
theorem isZero_action_of_left {m : M.carrier} (h : IsZero m) (a : A.carrier) :
    IsZero (m ⊙ᵣ a) :=
  (actionRight M.carrier a).map_isZero h

/-- The product of pairs on sides, not both that of `M`. -/
theorem onSide_tensor {b b' : Bool} {X Y : SquareZero A M} (hX : OnSide b X) (hY : OnSide b' Y)
    (h : ¬(b = true ∧ b' = true)) : OnSide (b || b') (X ⊗ Y) := by
  cases b <;> cases b'
  · exact (biprod_isZero_iff _ _).2
      ⟨isZero_action_of_left hX Y.fst, isZero_action_of_left hY X.fst⟩
  · exact (tensorLeft X.fst).map_isZero hY
  · exact (tensorRight Y.fst).map_isZero hX
  · exact absurd ⟨rfl, rfl⟩ h

/-- The unit is on the side of `A`. -/
theorem onSide_unit : OnSide false (𝟙_ (SquareZero A M)) :=
  isZero_zero M.carrier

variable [BraidedCategory (SquareZero A M)] [BalancedBraided (SquareZero A M)]
  {σ : DiscCocone k (SquareZero A M) (SquareZero A M) HalfPlane.orientation}
  {ψ : σ.oneDisc HalfPlane.whole ≅ 𝟭 (SquareZero A M)}

open HalfPlane in
/-- The labels sent to each target give its value their side. -/
def HasSides {m n : ℕ} (f : Mor m n) : Prop :=
  ∀ (c : Fin m → Bool) (X : Fin m → SquareZero A M) (j : Fin n),
    (∀ i, f.index i = some j → OnSide (c i) (X i)) →
    (∀ i i', f.index i = some j → f.index i' = some j → c i = true → c i' = true → i = i') →
      OnSide (decide (∃ i, f.index i = some j ∧ c i = true)) (((Val σ m n).obj ⟨f⟩).obj X j)

open HalfPlane in
/-- The sides of the values at the morphisms of families of half planes. -/
theorem onSide_value (V : ValComparison σ ψ) {m n : ℕ} (f : Mor m n) : HasSides (σ := σ) f := by
  refine Mor.induction (P := fun {_ _} f => HasSides (σ := σ) f) ?_ ?_ ?_ ?_ ?_ f
  · intro n c X j hX h
    have e := Pi.isoApp ((idAt σ ψ n).app X) j
    refine OnSide.of_iso ?_ e
    have hd : decide (∃ i, (Mor.id n).index i = some j ∧ c i = true) = c j :=
      Bool.eq_iff_iff.2 (decide_eq_true_iff.trans
        ⟨fun ⟨i, hi, hc⟩ => Option.some.inj hi ▸ hc, fun hc => ⟨j, rfl, hc⟩⟩)
    rw [hd]
    exact hX j rfl
  · rintro m n f g ⟨γ⟩ hf c X j hX h
    have hi : f.index = g.index :=
      (index_eq_of_hom (f := ⟨f⟩) (g := ⟨g⟩) (Path.Homotopic.Quotient.mk γ)).symm
    have e := Pi.isoApp (((Val σ m n).mapIso (asIso (C := FundamentalGroupoid (Mor m n))
      (X := ⟨f⟩) (Y := ⟨g⟩) (Path.Homotopic.Quotient.mk γ))).app X) j
    refine OnSide.of_iso ?_ e.symm
    have := hf c X j (fun i hij => hX i (hi ▸ hij))
      (fun i i' h₁ h₂ => h i i' (hi ▸ h₁) (hi ▸ h₂))
    simpa only [hi] using this
  · intro l m n p hp f hf c X j hX h
    have e := Pi.isoApp ((V.comp (Mor.inert p hp) f).app X ≪≫
      ((Val σ m n).obj ⟨f⟩).mapIso ((inertAt σ ψ p hp).app X)) j
    refine OnSide.of_iso ?_ e
    have hs : ∀ a, p (source p hp a) = some a := fun a => (hp a).choose_spec.1
    have := hf (fun a => c (source p hp a)) ((inertLabel p hp).obj X) j
      (fun a ha => hX _ (by rw [Mor.index_comp, Mor.index_inert, hs]; exact ha))
      (fun a a' ha ha' hc hc' => Option.some.inj ((hs a).symm.trans
        ((congrArg p (h _ _ (by rw [Mor.index_comp, Mor.index_inert, hs]; exact ha)
          (by rw [Mor.index_comp, Mor.index_inert, hs]; exact ha') hc hc')).trans (hs a'))))
    refine Eq.mp (congrArg (fun b => OnSide b _) (decide_eq_decide.2 ⟨?_, ?_⟩)) this
    · rintro ⟨a, ha, hc⟩
      exact ⟨source p hp a, by rw [Mor.index_comp, Mor.index_inert, hs]; exact ha, hc⟩
    · rintro ⟨i, hij, hc⟩
      obtain ⟨a, ha, hf'⟩ := Mor.exists_of_index_comp _ _ hij
      obtain rfl : i = source p hp a := (hp a).choose_spec.2 i ha
      exact ⟨a, hf', hc⟩
  · intro r n f hf c X j hX h
    have e := Pi.isoApp ((V.comp (pairMor r) f).app X ≪≫
      ((Val σ (r + 1) n).obj ⟨f⟩).mapIso ((mergeAt σ ψ r).app X)) j
    refine OnSide.of_iso ?_ e
    have := hf (Fin.cons (c 0 || c 1) fun i => c i.succ.succ)
      ((DiscTuple.merge (SquareZero A M) r).obj X) j
      (Fin.cases (fun ha => onSide_tensor (hX 0 ha) (hX 1 ha)
          fun hc => Fin.zero_ne_one (h 0 1 ha ha hc.1 hc.2))
        fun i ha => hX i.succ.succ ha)
      (fun a a' ha ha' hc hc' => by
        have key : ∀ a : Fin (r + 1), f.index a = some j →
            (Fin.cons (c 0 || c 1) (fun i => c i.succ.succ) : Fin (r + 1) → Bool) a = true →
            ∃ i, (DiscConfiguration.pair r).target i = a ∧ ((pairMor r).comp f).index i = some j ∧
              c i = true := by
          refine Fin.cases (fun ha hc => ?_) fun i ha hc => ⟨i.succ.succ, rfl, ha, hc⟩
          rcases Bool.or_eq_true_iff.1 hc with hc | hc
          exacts [⟨0, rfl, ha, hc⟩, ⟨1, rfl, ha, hc⟩]
        obtain ⟨i, rfl, hi, hci⟩ := key a ha hc
        obtain ⟨i', rfl, hi', hci'⟩ := key a' ha' hc'
        exact congrArg _ (h i i' hi hi' hci hci'))
    refine Eq.mp (congrArg (fun b => OnSide b _) (decide_eq_decide.2 ⟨?_, ?_⟩)) this
    · rintro ⟨a, ha, hc⟩
      induction a using Fin.cases with
      | zero =>
        rcases Bool.or_eq_true_iff.1 hc with hc | hc
        exacts [⟨0, ha, hc⟩, ⟨1, ha, hc⟩]
      | succ i => exact ⟨i.succ.succ, ha, hc⟩
    · rintro ⟨i, hi, hc⟩
      refine ⟨(DiscConfiguration.pair r).target i, hi, ?_⟩
      induction i using Fin.cases with
      | zero => exact Bool.or_eq_true_iff.2 (.inl hc)
      | succ i =>
        induction i using Fin.cases with
        | zero => exact Bool.or_eq_true_iff.2 (.inr hc)
        | succ i => exact hc
  · intro r n f hf c X j hX h
    have e := Pi.isoApp ((V.comp (dropMor r) f).app X ≪≫
      ((Val σ (r + 1) n).obj ⟨f⟩).mapIso ((dropAt σ ψ r).app X)) j
    refine OnSide.of_iso ?_ e
    have := hf (Fin.cons false c) ((DiscTuple.addUnit (SquareZero A M) r).obj X) j
      (Fin.cases (fun _ => onSide_unit) fun i ha => hX i ha)
      (Fin.cases (fun _ _ _ hc => nomatch hc) fun i => Fin.cases (fun _ _ _ hc' => nomatch hc')
        fun i' ha ha' hc hc' => congrArg Fin.succ (h i i' ha ha' hc hc'))
    refine Eq.mp (congrArg (fun b => OnSide b _) (decide_eq_decide.2 ⟨?_, ?_⟩)) this
    · rintro ⟨a, ha, hc⟩
      induction a using Fin.cases with
      | zero => exact nomatch hc
      | succ i => exact ⟨i, ha, hc⟩
    · rintro ⟨i, hi, hc⟩
      exact ⟨i.succ, hi, hc⟩

end FactorizationHomology.Bridge.SquareZero

end
