/-
Tests for the idempotent completion `U̇` of the 2-category of Khovanov and Lauda.
-/
import Canon.Bicategory.ShiftedIdempotentCompletion.Sanity
import Canon.KacMoody.DividedPower
import Canon.KacMoody.DividedPower.Sanity
import Canon.KacMoody.Grading.Sanity
import Canon.KacMoody.IdempotentCompletion
import Canon.Lemmas.Bicategory.FormalSumsAdjunction
import Canon.Lemmas.Bicategory.ShiftedAdjunction
import Canon.KacMoody.LaudaKaroubi

/-!
# Tests for the idempotent completion `U̇` of the 2-category of Khovanov and Lauda

* The comparison is fully faithful and universal, idempotents split and the hom categories have
  finite direct sums; composites of images of shifted 1-morphisms are images of composites.
* The shift translates every summand, and the graded hom of two shifted 1-morphisms is the
  space of all their 2-morphisms.
* Every divided power `E_w 1_λ {s}` is a 1-morphism of `U̇`: the image of the idempotent `e_w`.
* The images of `E_i 1_λ` and of `F_i 1_{λ + α_i}` have right adjoints in `U̇`, the images of
  shifts of each other: `E_i 1_λ ⊣ F_i 1_{λ + α_i}{-d_i (1 + ⟨h_i, λ⟩)}` and
  `F_i 1_{λ + α_i} ⊣ E_i 1_λ{d_i (⟨h_i, λ + α_i⟩ - 1)}`.
* `U̇(λ, μ)` is a hom category of it; for `sl₂` the word `E` occurs in `U̇(-1, 1)` and no word
  in `U̇(-1, 0)`.
* `U̇(λ, μ)` is the universal category with split idempotents under the category of formal sums,
  and in it `E_i ⋯ E_i 1_λ` is the sum of `n!` shifts of the divided power, the same for `F_i`.
* Over `ℚ × ℚ` every idempotent of `U̇(1, 1)` splits, the scalar `(1, 0)` among them.
* Composition adds shifts, composes words and takes the horizontal composite of the idempotents
  entry by entry; an image of the idempotent `0` composes to a zero 1-morphism; in `U̇` the
  composite of `E_i 1_λ` and `E_i 1_{λ + α_i}` is `E_i^{(2)}{d_i} ⊕ E_i^{(2)}{-d_i}`, and the
  comparison is linear.
* For `sl₂` it is Lauda's `U̇`; over `ℚ` the dot of `E 1_{-1}` has degree `2` and no other, and
  a shifted 1-morphism differs from its shift by `1`, and the dot is no morphism from
  `E 1_{-1}{0}` to `E 1_{-1}{2}` or to `E 1_{-1}{0}`.
-/

namespace KacMoody.IdempotentCompletionTests

open CategoryTheory CategoryTheory.Bicategory Limits PresentedBicategory

universe u v w

section General

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)]

/-- The hom categories of `U̇` split idempotents and have finite direct sums, and the comparison
is fully faithful and universal among functors to categories in which idempotents split. -/
theorem comparison :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∀ a b : FormalSums (Shifted (U k α h Q c)),
      ((U.idempotentCompletion k α h Q c C hα hQ0 hQ).1.obj a).as = a ∧
        IsIdempotentComplete ((U.idempotentCompletion k α h Q c C hα hQ0 hQ).1.obj a ⟶
          (U.idempotentCompletion k α h Q c C hα hQ0 hQ).1.obj b) ∧
        HasFiniteBiproducts ((U.idempotentCompletion k α h Q c C hα hQ0 hQ).1.obj a ⟶
          (U.idempotentCompletion k α h Q c C hα hQ0 hQ).1.obj b) ∧
        (∀ F G : a ⟶ b, Function.Bijective fun η : F ⟶ G =>
          (U.idempotentCompletion k α h Q c C hα hQ0 hQ).1.map₂ η) ∧
        ∀ (D : Type w) [Category.{w} D] [IsIdempotentComplete D],
          ((Functor.whiskeringLeft (a ⟶ b)
            ((U.idempotentCompletion k α h Q c C hα hQ0 hQ).1.obj a ⟶
              (U.idempotentCompletion k α h Q c C hα hQ0 hQ).1.obj b) D).obj
            ((U.idempotentCompletion k α h Q c C hα hQ0 hQ).1.mapFunctor a b)).IsEquivalence := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact fun a b => ⟨rfl,
    ShiftedIdempotentCompletionSanity.isIdempotentComplete_hom k
      (fun r _ hx => U.smul_mem_grading_deg C hα hQ0 hQ r hx) a b,
    ShiftedIdempotentCompletionSanity.hasFiniteBiproducts_hom k
      (fun r _ hx => U.smul_mem_grading_deg C hα hQ0 hQ r hx) a b,
    fun F G => ShiftedIdempotentCompletionSanity.comparison_map₂_bijective k
      (fun r _ hx => U.smul_mem_grading_deg C hα hQ0 hQ r hx) F G,
    fun D _ _ => ShiftedIdempotentCompletionSanity.whiskeringLeft_mapFunctor_isEquivalence k
      (fun r _ hx => U.smul_mem_grading_deg C hα hQ0 hQ r hx) a b D⟩

/-- Composition in `U̇` is induced by that of `U`: the composite of the images of two formal
direct sums is isomorphic to the image of their composite. -/
theorem nonempty_comp_iso :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∀ {a b d : FormalSums (Shifted (U k α h Q c))} (F : a ⟶ b) (G : b ⟶ d),
      Nonempty ((U.idempotentCompletion k α h Q c C hα hQ0 hQ).1.map F ≫
          (U.idempotentCompletion k α h Q c C hα hQ0 hQ).1.map G ≅
        (U.idempotentCompletion k α h Q c C hα hQ0 hQ).1.map (F ≫ G)) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  intro a b d F G
  exact ⟨((U.idempotentCompletion k α h Q c C hα hQ0 hQ).1.mapComp F G).symm⟩

/-- The shift by `s` of the image of a shifted 1-morphism `x{t}` is the image of `x{t + s}`, and
the graded hom between two such images is the space of all 2-morphisms between them. -/
theorem shift_and_gradedHom :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∀ {a b : FormalSums (Shifted (U k α h Q c))} (x y : a.as ⟶ b.as),
      (∀ s : ℤ, ((U.idempotentCompletion k α h Q c C hα hQ0 hQ).2.1 _ _ s).obj
          ((U.idempotentCompletion k α h Q c C hα hQ0 hQ).1.map (Shifted.oneSum x)) =
        (U.idempotentCompletion k α h Q c C hα hQ0 hQ).1.map
          (Shifted.oneSum (Shifted.translate x s))) ∧
      Nonempty ((U.idempotentCompletion k α h Q c C hα hQ0 hQ).2.2
          ((U.idempotentCompletion k α h Q c C hα hQ0 hQ).1.map (Shifted.oneSum x))
          ((U.idempotentCompletion k α h Q c C hα hQ0 hQ).1.map (Shifted.oneSum y)) ≃ₗ[k]
        (x.hom ⟶ y.hom)) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  intro a b x y
  exact ⟨fun s => ShiftedIdempotentCompletionSanity.shift_obj_single k
      (fun r _ hx => U.smul_mem_grading_deg C hα hQ0 hQ r hx) x s,
    ⟨(ShiftedIdempotentCompletionSanity.exists_enrichedHom_linearEquiv k
      (fun r _ hx => U.smul_mem_grading_deg C hα hQ0 hQ r hx) x y).choose⟩⟩

/-- In `U̇` the image of `E_i 1_λ` is left adjoint to that of `F_i 1_{λ + α_i}` shifted by
`-d_i (1 + ⟨h_i, λ⟩)`, and the image of `F_i 1_{λ + α_i}` to that of `E_i 1_λ` shifted by
`d_i (⟨h_i, λ + α_i⟩ - 1)`: the cups and caps with these shifts preserve the degree. -/
theorem adjunctions_E_F (i : I) (lam : X) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    let a : FormalSums (Shifted (U k α h Q c)) := FormalSums.of ⟨U.obj k α h Q c lam⟩
    let b : FormalSums (Shifted (U k α h Q c)) := FormalSums.of ⟨U.obj k α h Q c (lam + α i)⟩
    let E : a.as.as ⟶ b.as.as := U.E k α h Q c i lam (lam + α i) rfl
    let F : b.as.as ⟶ a.as.as :=
      U.F k α h Q c i (lam + α i) lam (add_sub_cancel_right lam (α i))
    let Φ := (U.idempotentCompletion k α h Q c C hα hQ0 hQ).1
    Nonempty (Bicategory.Adjunction (Φ.map (Shifted.oneSum (Shifted.shift E 0) : a ⟶ b))
        (Φ.map (Shifted.oneSum (Shifted.shift F (-((C.d i : ℤ) * (1 + h i lam)))) : b ⟶ a))) ∧
      Nonempty (Bicategory.Adjunction (Φ.map (Shifted.oneSum (Shifted.shift F 0) : b ⟶ a))
        (Φ.map (Shifted.oneSum
          (Shifted.shift E ((C.d i : ℤ) * (h i (lam + α i) - 1))) : a ⟶ b))) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have hh : h i (α i) = 2 := by rw [hα, C.cartan_diag]
  intro a b E F Φ
  have h1 : Shifted.shift E 0 ⊣ Shifted.shift F (-((C.d i : ℤ) * (1 + h i lam))) :=
    Shifted.adjunction (KacMoody.Sanity.U_adjunction k α h Q c i lam)
      (KacMoody.Sanity.U_unit_mem_deg k α h Q c C hα hQ0 hQ i lam)
      (Grading.mem_of_eq (by rw [map_add, hh]; ring)
        (KacMoody.Sanity.U_counit_mem_deg k α h Q c C hα hQ0 hQ i (lam + α i)))
      (zero_add _)
  have h2 : Shifted.shift F 0 ⊣ Shifted.shift E ((C.d i : ℤ) * (h i (lam + α i) - 1)) :=
    Shifted.adjunction (KacMoody.Sanity.U_adjunction' k α h Q c i lam)
      (KacMoody.Sanity.U_lunit_mem_deg k α h Q c C hα hQ0 hQ i (lam + α i))
      (Grading.mem_of_eq (by rw [map_add, hh]; ring)
        (KacMoody.Sanity.U_lcounit_mem_deg k α h Q c C hα hQ0 hQ i lam))
      (by ring)
  exact ⟨⟨Φ.mapAdjunction (FormalSums.adjunctionSingle h1)⟩,
    ⟨Φ.mapAdjunction (FormalSums.adjunctionSingle h2)⟩⟩

/-- The divided power `E_w 1_λ {s}` is a 1-morphism of `U̇`: it is a retract of the image of
`E_ŵ 1_λ {divShift w + s}` and cuts it out by the idempotent `e_w`. -/
theorem divObj_retract (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) (s : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∃ P : (U.idempotentCompletion k α h Q c C hα hQ0 hQ).1.obj
          (FormalSums.of ⟨U.obj k α h Q c lam⟩) ⟶
        (U.idempotentCompletion k α h Q c C hα hQ0 hQ).1.obj
          (FormalSums.of ⟨U.obj k α h Q c mu⟩),
      P = U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw s ∧
      ((U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw s).p PUnit.unit PUnit.unit).1 =
        U.divIdem k α h Q c w lam mu hw ∧
      ∃ (i : P ⟶ (U.idempotentCompletion k α h Q c C hα hQ0 hQ).1.map P.X)
        (r : (U.idempotentCompletion k α h Q c C hα hQ0 hQ).1.map P.X ⟶ P),
        i ≫ r = 𝟙 P ∧
          r ≫ i = (U.idempotentCompletion k α h Q c C hα hQ0 hQ).1.map₂ P.p := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact ⟨U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw s, rfl, rfl,
    ShiftedIdempotentCompletionSanity.exists_retract k
      (fun r _ hx => U.smul_mem_grading_deg C hα hQ0 hQ r hx) _⟩

/-- The objects of `U̇(λ, μ)` are the idempotents on formal sums of shifted 1-morphisms, the
divided powers among them, and in `U̇(λ, μ)` every idempotent splits. -/
theorem completedHom_spec (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    IsIdempotentComplete (U.completedHom k α h Q c C hα hQ0 hQ lam mu) ∧
      ∃ P : U.completedHom k α h Q c C hα hQ0 hQ lam mu,
        P = U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw 0 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact ⟨(comparison C hα hQ0 hQ (FormalSums.of ⟨U.obj k α h Q c lam⟩)
      (FormalSums.of ⟨U.obj k α h Q c mu⟩)).2.1,
    ⟨U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw 0, rfl⟩⟩

/-- `U̇(λ, μ)` is the Karoubi envelope: the formal sums from `λ` to `μ` map to it fully faithfully,
every object is a retract of one in the image, and restriction along that functor is an
equivalence for the functors to a category in which idempotents split. -/
theorem completedHom_universal (lam mu : X) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∃ T : ((FormalSums.of ⟨U.obj k α h Q c lam⟩ : FormalSums (Shifted (U k α h Q c))) ⟶
        FormalSums.of ⟨U.obj k α h Q c mu⟩) ⥤ U.completedHom k α h Q c C hα hQ0 hQ lam mu,
      T.Full ∧ T.Faithful ∧ IsIdempotentComplete (U.completedHom k α h Q c C hα hQ0 hQ lam mu) ∧
      (∀ P : U.completedHom k α h Q c C hα hQ0 hQ lam mu,
        ∃ F, Nonempty (Retract P (T.obj F))) ∧
      ∀ (D : Type w) [Category.{w} D] [IsIdempotentComplete D],
        ((Functor.whiskeringLeft _ _ D).obj T).IsEquivalence := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact ⟨Idempotents.toKaroubi _, inferInstanceAs (Idempotents.toKaroubi _).Full,
    inferInstanceAs (Idempotents.toKaroubi _).Faithful,
    inferInstanceAs (IsIdempotentComplete (Idempotents.Karoubi _)),
    fun P => ⟨P.X, ⟨⟨P.decompId_i, P.decompId_p, P.decompId.symm⟩⟩⟩,
    fun D _ _ => inferInstanceAs
      ((Functor.whiskeringLeft _ (Idempotents.Karoubi _) D).obj
        (Idempotents.toKaroubi _)).IsEquivalence⟩

/-- In `U̇(λ, μ)` the 1-morphism `E_i ⋯ E_i 1_λ` of `n` letters is the direct sum of shifts of
`E_i^{(n)} 1_λ`, as many as `n!` and with the coefficients of the quantum factorial. -/
theorem completedHom_E_pow (i : I) (n : ℕ) (lam mu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (List.replicate n (1, i, 1)) = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, n)] = mu) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ) (P : U.completedHom k α h Q c C hα hQ0 hQ lam mu)
      (R : ι → U.completedHom k α h Q c C hα hQ0 hQ lam mu),
      P = U.divPowObj k α h Q c C hα hQ0 hQ (List.replicate n (1, i, 1)) lam mu hw' 0 ∧
      (∀ j, R j = U.divPowObj k α h Q c C hα hQ0 hQ [(1, i, n)] lam mu hw
        ((2 * (e j : ℤ) - (n.choose 2 : ℕ)) * (C.d i : ℤ))) ∧
      (∀ (S : Type) [CommSemiring S] (q : S),
        ∑ j, q ^ e j = ∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1), q ^ s) ∧
      Nonempty (P ≅ ⨁ R) := by
  obtain ⟨ι, _, e, hc, hiso⟩ :=
    DividedPower.U_divObj_replicate_E_iso k α h Q c C hα hQ0 hQ i n lam mu hw' hw
  exact ⟨ι, inferInstance, e, _, _, rfl, fun _ => rfl, hc, hiso⟩

/-- In `U̇(λ, μ)` the 1-morphism `F_i ⋯ F_i 1_λ` of `n` letters is the direct sum of shifts of
`F_i^{(n)} 1_λ`, with the coefficients of the quantum factorial. -/
theorem completedHom_F_pow (i : I) (n : ℕ) (lam mu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (List.replicate n (-1, i, 1)) = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, n)] = mu) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ) (P : U.completedHom k α h Q c C hα hQ0 hQ lam mu)
      (R : ι → U.completedHom k α h Q c C hα hQ0 hQ lam mu),
      P = U.divPowObj k α h Q c C hα hQ0 hQ (List.replicate n (-1, i, 1)) lam mu hw' 0 ∧
      (∀ j, R j = U.divPowObj k α h Q c C hα hQ0 hQ [(-1, i, n)] lam mu hw
        ((2 * (e j : ℤ) - (n.choose 2 : ℕ)) * (C.d i : ℤ))) ∧
      (∀ (S : Type) [CommSemiring S] (q : S),
        ∑ j, q ^ e j = ∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1), q ^ s) ∧
      Nonempty (P ≅ ⨁ R) := by
  obtain ⟨ι, _, e, hc, hiso⟩ :=
    DividedPower.U_divObj_replicate_F_iso k α h Q c C hα hQ0 hQ i n lam mu hw' hw
  exact ⟨ι, inferInstance, e, _, _, rfl, fun _ => rfl, hc, hiso⟩

/-- The comparison is linear: on each entry it adds and scales as `U` does. -/
theorem comparison_linear :
    letI := U.grading k α h Q c C hα hQ0 hQ
    letI := Shifted.formalSumsHomLinear k (U k α h Q c) fun r _ hx =>
      U.smul_mem_grading_deg C hα hQ0 hQ r hx
    ∀ {a b : FormalSums (Shifted (U k α h Q c))} {F G : a ⟶ b} (r : k) (η θ : F ⟶ G) (i : F.ι)
      (j : G.ι),
      (((U.idempotentCompletion k α h Q c C hα hQ0 hQ).1.map₂ (r • η + θ)).f i j).1 =
        r • (((U.idempotentCompletion k α h Q c C hα hQ0 hQ).1.map₂ η).f i j).1 +
          (((U.idempotentCompletion k α h Q c C hα hQ0 hQ).1.map₂ θ).f i j).1 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  intro a b F G r η θ i j
  rfl

/-- A composite in `U̇` is indexed by pairs of summands: the words are composed, the shifts are
added, and an entry of the idempotent is the horizontal composite in `U` of the two entries. -/
theorem comp_entries :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∀ {a b d : LocalIdempotentCompletion (FormalSums (Shifted (U k α h Q c)))} (P : a ⟶ b)
      (R : b ⟶ d) (i i' : P.X.ι) (j j' : R.X.ι),
      (((P ≫ R).X.X (i, j)).hom = (P.X.X i).hom ≫ (R.X.X j).hom ∧
        ((P ≫ R).X.X (i, j)).shift = (P.X.X i).shift + (R.X.X j).shift) ∧
        ((P ≫ R).p (i, j) (i', j')).1 =
          (P.p i i').1 ▷ (R.X.X j).hom ≫ (P.X.X i').hom ◁ (R.p j j').1 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  intro a b d P R i i' j j'
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  have e : matCompMap P.p (𝟙 R.X) ≫ matCompMap (𝟙 P.X) R.p = matCompMap P.p R.p := by
    rw [← matCompMap_comp, Category.comp_id, Category.id_comp]
  exact congrArg Subtype.val (congrFun (congrFun e (i, j)) (i', j'))

/-- The image of the zero idempotent is a zero 1-morphism, and so is every composite with it. -/
theorem comp_isZero_of_idem_zero :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∀ {a b d : LocalIdempotentCompletion (FormalSums (Shifted (U k α h Q c)))} (P : a ⟶ b)
      (R : b ⟶ d), P.p = 0 → IsZero P ∧ IsZero (P ≫ R) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  intro a b d P R hP
  refine ⟨(IsZero.iff_id_eq_zero P).2 (Idempotents.Karoubi.Hom.ext hP),
    (IsZero.iff_id_eq_zero (P ≫ R)).2 (Idempotents.Karoubi.Hom.ext ?_)⟩
  show P.p ▷ R.X ≫ P.X ◁ R.p = 0
  rw [hP, CategoryTheory.Bicategory.zero_whiskerRight, Limits.zero_comp]

set_option maxHeartbeats 1000000 in
/-- In `U̇` the composite of the images of `E_i 1_λ` and of `E_i 1_{λ + α_i}` is the sum of the
shifts by `d_i` and by `-d_i` of the divided power `E_i^{(2)} 1_λ`. -/
theorem E_comp_E_iso (i : I) (lam : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = lam + α i + α i) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    let a : FormalSums (Shifted (U k α h Q c)) := FormalSums.of ⟨U.obj k α h Q c lam⟩
    let b : FormalSums (Shifted (U k α h Q c)) := FormalSums.of ⟨U.obj k α h Q c (lam + α i)⟩
    let d : FormalSums (Shifted (U k α h Q c)) :=
      FormalSums.of ⟨U.obj k α h Q c (lam + α i + α i)⟩
    let Φ := U.idempotentCompletion k α h Q c C hα hQ0 hQ
    ∀ (P : Φ.1.obj a ⟶ Φ.1.obj d) (R : Φ.1.obj a ⟶ Φ.1.obj d),
      P = U.divPowObj k α h Q c C hα hQ0 hQ [(1, i, 2)] lam (lam + α i + α i) hw (C.d i : ℤ) →
      R = U.divPowObj k α h Q c C hα hQ0 hQ [(1, i, 2)] lam (lam + α i + α i) hw
        (-(C.d i : ℤ)) →
      Nonempty (Φ.1.map (Shifted.oneSum (Shifted.shift
            (U.E k α h Q c i lam (lam + α i) rfl) 0) : a ⟶ b) ≫
          Φ.1.map (Shifted.oneSum (Shifted.shift
            (U.E k α h Q c i (lam + α i) (lam + α i + α i) rfl) 0) : b ⟶ d) ≅ P ⊞ R) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  intro a b d Φ P R hP hR
  subst hP hR
  have hw' : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (1, i, 1)] = lam + α i + α i := by
    simp [QuantumGroup.Udot.wtDiv, add_assoc]
  let x : a.as ⟶ b.as := Shifted.shift (U.E k α h Q c i lam (lam + α i) rfl) 0
  let y : b.as ⟶ d.as :=
    Shifted.shift (U.E k α h Q c i (lam + α i) (lam + α i + α i) rfl) 0
  let e : (Shifted.oneSum x : a ⟶ b) ≫ (Shifted.oneSum y : b ⟶ d) ≅
      (Shifted.oneSum (x ≫ y) : a ⟶ d) :=
    { hom := fun _ _ => 𝟙 (x ≫ y)
      inv := fun _ _ => 𝟙 (x ≫ y)
      hom_inv_id := Mat_.hom_ext _ _ fun ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩ => by
        refine (Mat_.comp_apply _ _ _ _).trans ?_
        show ∑ _ : PUnit, 𝟙 (x ≫ y) ≫ 𝟙 (x ≫ y) = _
        rw [Fintype.sum_unique, Category.comp_id]
        erw [Mat_.id_apply_self]
        rfl
      inv_hom_id := Mat_.hom_ext _ _ fun ⟨⟩ ⟨⟩ => by
        refine (Mat_.comp_apply _ _ _ _).trans ?_
        show ∑ _ : PUnit × PUnit, 𝟙 (x ≫ y) ≫ 𝟙 (x ≫ y) = _
        rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique, Category.comp_id]
        erw [Mat_.id_apply_self] }
  obtain ⟨i₀⟩ := SplitGrothendieck.nonempty_karOfIdem_iso_of_eq (B := U k α h Q c)
    (f := U.word k α h Q c [(1, i, 1), (1, i, 1)] lam (lam + α i + α i) hw')
    (s := 0 + 0) (s' := divShift C [(1, i, 1), (1, i, 1)] + 0) (by simp [divShift])
    (e := 𝟙 _) (e' := U.divIdem k α h Q c [(1, i, 1), (1, i, 1)] lam (lam + α i + α i) hw')
    (DividedPower.divIdem_eq_id _ (by simp) lam _ hw').symm (Category.id_comp _) (Grading.id_mem _)
    (U.divIdem_comp_self k α h Q c hQ0 _ lam _ hw')
    (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ lam _ hw')
  obtain ⟨i₁⟩ := DividedPower.U_divObj_E_E_iso k α h Q c C hα hQ0 hQ i lam hw' hw
  refine ⟨(Φ.1.mapComp _ _).symm ≪≫ Φ.1.map₂Iso e ≪≫ ?_ ≪≫ i₀ ≪≫ i₁⟩
  refine eqToIso (Idempotents.Karoubi.ext rfl ?_)
  refine Eq.trans (Category.comp_id _) (Eq.trans ?_ (Category.id_comp _).symm)
  exact Mat_.hom_ext _ _ fun ⟨⟩ ⟨⟩ => Mat_.id_apply_self _ _

end General

/-- For `sl₂` over a field, `U̇` is the 2-category `U̇` of Lauda. -/
theorem eq_lauda (k : Type w) [Field k] :
    (U.idempotentCompletion k RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
      sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      fun i j hij => absurd (Subsingleton.elim i j) hij) = Lauda.UDot k :=
  rfl

/-- Over `ℚ` the dot of `E 1_{-1}` is an element of degree `2`, and of no other degree, of the
graded endomorphisms of the image of `E 1_{-1}`. -/
theorem dot_mem_iff :
    letI := Lauda.diagramsOverGrading ℚ
    let x : (FormalSums.of ⟨U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
          (-1)⟩ : FormalSums (Shifted (Lauda.DiagramsOver ℚ))).as ⟶
        (FormalSums.of ⟨U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
          (-1 + 2)⟩ : FormalSums (Shifted (Lauda.DiagramsOver ℚ))).as :=
      Shifted.shift (U.E ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1)
        (-1 + 2) rfl) 0
    let P := (U.idempotentCompletion ℚ RankOne.root RankOne.coroot (fun _ _ => 0)
      (fun _ _ => 1) sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      fun i j hij => absurd (Subsingleton.elim i j) hij).1.map (Shifted.oneSum x)
    ∃ e : (U.idempotentCompletion ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
          sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
          fun i j hij => absurd (Subsingleton.elim i j) hij).2.2 P P ≃ₗ[ℚ]
        (U.E ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1) (-1 + 2) rfl ⟶
          U.E ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1) (-1 + 2) rfl),
      ∀ s : ℤ,
        (∃ φ ∈ ShiftedIdempotentCompletionSanity.enrichedHomDegree ℚ
            (B := Lauda.DiagramsOver ℚ) (fun r _ hx => U.smul_mem_grading_deg sl2CartanDatum
              (fun _ _ => rfl) (fun _ => rfl)
              (fun i j hij => absurd (Subsingleton.elim i j) hij) r hx) P P s,
          e φ = U.dot ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1)) ↔
          s = 2 :=
  ShiftedIdempotentCompletionSanity.kacMoody_sl2_dot_mem_enrichedHomDegree_iff

set_option maxHeartbeats 1000000 in
/-- An entry from `E 1_{-1}{0}` to `E 1_{-1}{2}` has degree `-2`: no 2-morphism between their
images is the dot, which has degree `2`. -/
theorem not_exists_dot_E_zero_E_two :
    let Φ := (U.idempotentCompletion ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
      sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      fun i j hij => absurd (Subsingleton.elim i j) hij).1
    letI : Grading (U ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)) :=
      (fun {B : Type} [Bicategory.{0, 0} B] [∀ x y : B, Preadditive (x ⟶ y)] {G : Grading B}
          (_ : @Pseudofunctor (FormalSums (Shifted B)) (@Shifted.instBicategoryFormalSums B _ _ G)
            (LocalIdempotentCompletion (FormalSums (Shifted B)))
            (@LocalIdempotentCompletion.bicategory _
              (@Shifted.instBicategoryFormalSums B _ _ G))) => G) Φ
    let a : FormalSums (Shifted (U ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1))) :=
      FormalSums.of ⟨U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) (-1)⟩
    let b : FormalSums (Shifted (U ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1))) :=
      FormalSums.of ⟨U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) (-1 + 2)⟩
    let E := U.E ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1) (-1 + 2) rfl
    ¬ ∃ φ : Φ.map (X := a) (Y := b) ⟨PUnit, fun _ => ⟨E, 0⟩⟩ ⟶
        Φ.map (X := a) (Y := b) ⟨PUnit, fun _ => ⟨E, 2⟩⟩,
      (φ.f PUnit.unit PUnit.unit).1 =
        U.dot ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1) := by
  rintro Φ a b E ⟨φ, hφ⟩
  have h := (φ.f PUnit.unit PUnit.unit).2
  rw [hφ] at h
  exact absurd ((Sanity.U_dot_mem_deg_iff _).1 h) (by decide)

set_option maxHeartbeats 1000000 in
/-- The 2-morphisms of `U̇` keep the degree: no endomorphism of the image of `E 1_{-1}{0}` is the
dot, which has degree `2`. -/
theorem not_exists_dot_E_zero_E_zero :
    let Φ := (U.idempotentCompletion ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
      sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      fun i j hij => absurd (Subsingleton.elim i j) hij).1
    letI : Grading (U ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)) :=
      (fun {B : Type} [Bicategory.{0, 0} B] [∀ x y : B, Preadditive (x ⟶ y)] {G : Grading B}
          (_ : @Pseudofunctor (FormalSums (Shifted B)) (@Shifted.instBicategoryFormalSums B _ _ G)
            (LocalIdempotentCompletion (FormalSums (Shifted B)))
            (@LocalIdempotentCompletion.bicategory _
              (@Shifted.instBicategoryFormalSums B _ _ G))) => G) Φ
    let a : FormalSums (Shifted (U ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1))) :=
      FormalSums.of ⟨U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) (-1)⟩
    let b : FormalSums (Shifted (U ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1))) :=
      FormalSums.of ⟨U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) (-1 + 2)⟩
    let E := U.E ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1) (-1 + 2) rfl
    ¬ ∃ φ : Φ.map (X := a) (Y := b) ⟨PUnit, fun _ => ⟨E, 0⟩⟩ ⟶
        Φ.map (X := a) (Y := b) ⟨PUnit, fun _ => ⟨E, 0⟩⟩,
      (φ.f PUnit.unit PUnit.unit).1 =
        U.dot ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1) := by
  rintro Φ a b E ⟨φ, hφ⟩
  have h := (φ.f PUnit.unit PUnit.unit).2
  rw [hφ] at h
  exact absurd ((Sanity.U_dot_mem_deg_iff _).1 h) (by decide)

/-- Over `ℚ` the shift by `1` does not fix the image of `E 1_{-1}`. -/
theorem shift_one_obj_ne :
    letI := Lauda.diagramsOverGrading ℚ
    let x : (FormalSums.of ⟨U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
          (-1)⟩ : FormalSums (Shifted (Lauda.DiagramsOver ℚ))).as ⟶
        (FormalSums.of ⟨U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
          (-1 + 2)⟩ : FormalSums (Shifted (Lauda.DiagramsOver ℚ))).as :=
      Shifted.shift (U.E ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1)
        (-1 + 2) rfl) 0
    let P := (U.idempotentCompletion ℚ RankOne.root RankOne.coroot (fun _ _ => 0)
      (fun _ _ => 1) sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      fun i j hij => absurd (Subsingleton.elim i j) hij).1.map (Shifted.oneSum x)
    ((U.idempotentCompletion ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
      sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      fun i j hij => absurd (Subsingleton.elim i j) hij).2.1 _ _ 1).obj P ≠ P := by
  intro x P h
  have h1 := congrArg (fun R => R.X) h
  injection h1 with _ _ h2
  have h3 := congrArg Shifted.Hom.shift (congrFun h2 PUnit.unit)
  exact absurd h3 (by decide)

/-- Over `ℚ` the shift by `1` takes the image of `E 1_{-1}` to that of `E 1_{-1}{1}`. -/
theorem shift_one_obj_eq :
    letI := Lauda.diagramsOverGrading ℚ
    let x : (FormalSums.of ⟨U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
          (-1)⟩ : FormalSums (Shifted (Lauda.DiagramsOver ℚ))).as ⟶
        (FormalSums.of ⟨U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
          (-1 + 2)⟩ : FormalSums (Shifted (Lauda.DiagramsOver ℚ))).as :=
      Shifted.shift (U.E ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1)
        (-1 + 2) rfl) 0
    let P := (U.idempotentCompletion ℚ RankOne.root RankOne.coroot (fun _ _ => 0)
      (fun _ _ => 1) sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      fun i j hij => absurd (Subsingleton.elim i j) hij).1.map (Shifted.oneSum x)
    ((U.idempotentCompletion ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
      sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      fun i j hij => absurd (Subsingleton.elim i j) hij).2.1 _ _ 1).obj P =
      (U.idempotentCompletion ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
      sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      fun i j hij => absurd (Subsingleton.elim i j) hij).1.map
        (Shifted.oneSum (Shifted.translate x 1)) := by
  intro x P
  exact (shift_and_gradedHom sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) x x).1 1

/-- The graded hom into a zero 1-morphism, the image of the empty sum, is trivial. -/
theorem subsingleton_gradedHom_empty :
    letI := Lauda.diagramsOverGrading ℚ
    let x : (FormalSums.of ⟨U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
          (-1)⟩ : FormalSums (Shifted (Lauda.DiagramsOver ℚ))).as ⟶
        (FormalSums.of ⟨U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
          (-1 + 2)⟩ : FormalSums (Shifted (Lauda.DiagramsOver ℚ))).as :=
      Shifted.shift (U.E ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1)
        (-1 + 2) rfl) 0
    Subsingleton ((U.idempotentCompletion ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
      sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      fun i j hij => absurd (Subsingleton.elim i j) hij).2.2
      ((U.idempotentCompletion ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
      sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      fun i j hij => absurd (Subsingleton.elim i j) hij).1.map (Shifted.oneSum x))
      ((U.idempotentCompletion ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
      sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      fun i j hij => absurd (Subsingleton.elim i j) hij).1.map
        (⟨PEmpty, PEmpty.elim⟩ :
          (FormalSums.of ⟨U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
            (-1)⟩ : FormalSums (Shifted (Lauda.DiagramsOver ℚ))) ⟶
          FormalSums.of ⟨U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
            (-1 + 2)⟩))) := by
  let _ := Lauda.diagramsOverGrading ℚ
  intro x
  refine ⟨fun f g => DFinsupp.ext fun t => ?_⟩
  exact Idempotents.Karoubi.Hom.ext (funext fun i => funext fun j => j.elim)

/-- The graded hom from `E 1_{-1}` to `E 1_{-1}{1}` consists of all the endomorphisms of
`E 1_{-1}`. -/
theorem nonempty_gradedHom_E_zero_E_one :
    letI := Lauda.diagramsOverGrading ℚ
    let E := U.E ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1) (-1 + 2) rfl
    let a : FormalSums (Shifted (Lauda.DiagramsOver ℚ)) :=
      FormalSums.of ⟨U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) (-1)⟩
    let b : FormalSums (Shifted (Lauda.DiagramsOver ℚ)) :=
      FormalSums.of ⟨U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) (-1 + 2)⟩
    let Φ := U.idempotentCompletion ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
      sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      fun i j hij => absurd (Subsingleton.elim i j) hij
    let x : a.as ⟶ b.as := Shifted.shift E 0
    let y : a.as ⟶ b.as := Shifted.shift E 1
    Nonempty (Φ.2.2 (Φ.1.map (Shifted.oneSum x)) (Φ.1.map (Shifted.oneSum y)) ≃ₗ[ℚ] (E ⟶ E)) := by
  intro E a b Φ x y
  exact (shift_and_gradedHom sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) x y).2

/-- Over `ℚ` some object of `U̇(-1, 1)` has the word `E` as a summand. -/
theorem exists_E_summand :
    ∃ (P : U.completedHom ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
        sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
        (fun i j hij => absurd (Subsingleton.elim i j) hij) (-1) (1)) (i : P.X.ι),
      (P.X.X i).hom.1 = [((1 : ℤˣ), ())] := by
  let _ := Lauda.diagramsOverGrading ℚ
  exact ⟨⟨Shifted.oneSum (Shifted.shift (U.E ℚ RankOne.root RankOne.coroot (fun _ _ => 0)
    (fun _ _ => 1) () (-1) 1 rfl) 0), 𝟙 _, Category.id_comp _⟩, PUnit.unit, rfl⟩

/-- Over `ℚ` every letter changes a weight by `2`, so the objects of `U̇(-1, 0)` have no
summands. -/
theorem isEmpty_summands_odd :
    ∀ P : U.completedHom ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
        sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
        (fun i j hij => absurd (Subsingleton.elim i j) hij) (-1) 0, IsEmpty P.X.ι := by
  intro P
  refine ⟨fun i => ?_⟩
  have key : ∀ w : List (ℤˣ × Unit), ∃ m : ℤ, wordAct (act RankOne.root) w (-1) = 2 * m - 1 := by
    intro w
    induction w with
    | nil => exact ⟨0, rfl⟩
    | cons l w ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨m + (l.1 : ℤ), ?_⟩
      show act RankOne.root l (wordAct (act RankOne.root) w (-1)) = _
      rw [hm]
      simp [act, RankOne.root]
      ring
  obtain ⟨m, hm⟩ := key (P.X.X i).hom.1
  have h : wordAct (act RankOne.root) (P.X.X i).hom.1 (-1) = 0 := (P.X.X i).hom.2
  omega

/-- Over `ℚ` there is no 1-morphism of `U` from `-1` to `0`, so `U̇(-1, 0)` is trivial. -/
theorem completedHom_odd_isZero :
    ∀ (hα : ∀ i j : Unit, RankOne.coroot i (RankOne.root j) = sl2CartanDatum.cartan i j)
      (hQ0 : ∀ _ : Unit, (0 : MvPolynomial (Fin 2) ℚ) = 0)
      (hQ : ∀ i j : Unit, i ≠ j → MvPolynomial.IsWeightedHomogeneous
        ![sl2CartanDatum.pairing i i, sl2CartanDatum.pairing j j] (0 : MvPolynomial (Fin 2) ℚ)
        (-(2 * sl2CartanDatum.pairing i j))),
      ∀ P : U.completedHom ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
        sl2CartanDatum hα hQ0 hQ (-1) 0, IsZero P := fun _ _ _ P =>
  (IsZero.iff_id_eq_zero P).mpr (Idempotents.Karoubi.Hom.ext
    (funext fun i => ((isEmpty_summands_odd P).false i).elim))

/-- Over `ℚ × ℚ` every idempotent of `U̇(1, 1)` splits, the scalar `(1, 0)` of the identity
1-morphism among them. -/
theorem completedHom_split_idempotents :
    ∀ (hα : ∀ i j : Unit, RankOne.coroot i (RankOne.root j) = sl2CartanDatum.cartan i j)
      (hQ0 : ∀ _ : Unit, (0 : MvPolynomial (Fin 2) (ℚ × ℚ)) = 0)
      (hQ : ∀ i j : Unit, i ≠ j → MvPolynomial.IsWeightedHomogeneous
        ![sl2CartanDatum.pairing i i, sl2CartanDatum.pairing j j]
        (0 : MvPolynomial (Fin 2) (ℚ × ℚ)) (-(2 * sl2CartanDatum.pairing i j))),
      IsIdempotentComplete (U.completedHom (ℚ × ℚ) RankOne.root RankOne.coroot (fun _ _ => 0)
        (fun _ _ => 1) sl2CartanDatum hα hQ0 hQ 1 1) := by
  intro hα hQ0 hQ
  let _ := U.grading (ℚ × ℚ) RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
    sl2CartanDatum hα hQ0 hQ
  exact (completedHom_universal sl2CartanDatum hα hQ0 hQ 1 1).choose_spec.2.2.1

/-- Over `ℚ` the comparison keeps the weights apart: the image of the weight `1` is the weight `1`,
as `U̇` has the objects of `U`. -/
theorem comparison_obj_one :
    letI := Lauda.diagramsOverGrading ℚ
    let a : FormalSums (Shifted (Lauda.DiagramsOver ℚ)) :=
      FormalSums.of ⟨U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) 1⟩
    ((U.idempotentCompletion ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
      sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      fun i j hij => absurd (Subsingleton.elim i j) hij).1.obj a).as = a :=
  rfl

end KacMoody.IdempotentCompletionTests
