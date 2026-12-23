import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RootLineDegree
import Canon.Lemmas.ClassicalLanglands.CurveBridge.LineClass
import Canon.Lemmas.ClassicalLanglands.Picard.Degree.Order
import Canon.Lemmas.LanglandsStatement.SatakeTorus.TorusDivisorOrder

/-!
# Zeros of maps of line bundles

A map of line bundles has a zero of some order at each point. It is the difference of the orders
of a rational section and its image.

## Main definitions and results

* `ClassicalLanglands.CurveBridge.zeroOrder`: the order of the zero of a map at a point.
* `ClassicalLanglands.CurveBridge.orderAt_app`: the order of the image of a rational section.
* `ClassicalLanglands.CurveBridge.zeroOrder_eq_zero_iff`: where a map is an isomorphism.
* `ClassicalLanglands.CurveBridge.finite_setOf_zeroOrder_ne_zero`: a map has finitely many zeros.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.Modules (nonempty_of_ne_zero)

namespace ClassicalLanglands.CurveBridge

variable {X : Scheme.{u}} {L N : X.Modules}

/-- The multiples of a frame by units are frames. -/
theorem isTrivializingSection_smul {U : X.Opens} {t : Γ(L, U)} (ht : L.IsTrivializingSection t)
    {a : Γ(X, U)} (ha : IsUnit a) : L.IsTrivializingSection (a • t) := fun W h ↦ by
  have h1 := (ht W h).comp (ha.map (X.presheaf.map (homOfLE h).op).hom).unit.mulRight.bijective
  convert! h1 using 1
  funext b
  exact (congrArg (b • ·) (Scheme.Modules.map_smul _ _ _ _)).trans (mul_smul _ _ _).symm

/-- A map of line bundles is an isomorphism where its coefficient in frames is a unit. -/
theorem isTrivializingSection_app {V : X.Opens} {t : Γ(L, V)} {u : Γ(N, V)}
    (hu : IsFrame N fun _ : Fin 1 ↦ u) {f : L ⟶ N} {a : Γ(X, V)} (h : f.app V t = a • u) :
    N.IsTrivializingSection
      (f.app (X.basicOpen a) (L.presheaf.map (homOfLE (X.basicOpen_le a)).op t)) := by
  have h2 : f.app (X.basicOpen a) (L.presheaf.map (homOfLE (X.basicOpen_le a)).op t) =
      X.presheaf.map (homOfLE (X.basicOpen_le a)).op a •
        N.presheaf.map (homOfLE (X.basicOpen_le a)).op u :=
    (ConcreteCategory.congr_hom (f.mapPresheaf.naturality (homOfLE (X.basicOpen_le a)).op) t).trans
      ((congrArg (N.presheaf.map (homOfLE (X.basicOpen_le a)).op) h).trans
        (Scheme.Modules.map_smul _ _ _ _))
  rw [h2]
  exact isTrivializingSection_smul
    (hu.restrict (X.basicOpen_le a)).isTrivializingSection_single
    (X.toRingedSpace.isUnit_res_basicOpen a)

variable [AlgebraicGeometry.IsIntegral X]

/-- A map into a module with frames that kills a frame of a line is zero. -/
theorem eq_zero_of_app_eq_zero (hN : HasFrames N) {V : X.Opens} [Nonempty V] {t : Γ(L, V)}
    (ht : L.IsTrivializingSection t) {f : L ⟶ N} (h : f.app V t = 0) : f = 0 := by
  refine hom_ext_fibreMap hN (LinearMap.ext_on_range
    (isFrame_single_of_isTrivializingSection ht).span_toFibre_eq_top fun _ ↦ ?_)
  rw [fibreMap_toFibre, fibreMap_toFibre, h]
  exact congrArg _ rfl

/-- The coefficient of a map of line bundles in frames near a point. -/
theorem exists_coefficient (hL : HasLineFrames L) (hN : HasLineFrames N) {f : L ⟶ N} (hf : f ≠ 0)
    (x : X) : ∃ (V : X.Opens) (_ : x ∈ V) (t : Γ(L, V)) (u : Γ(N, V)) (a : Γ(X, V)),
      IsFrame L (fun _ : Fin 1 ↦ t) ∧ IsFrame N (fun _ : Fin 1 ↦ u) ∧ a ≠ 0 ∧
        f.app V t = a • u := by
  obtain ⟨V₁, h₁, t, ht⟩ := hL x
  obtain ⟨V₂, h₂, u, hu⟩ := hN x
  have ht' := ht.restrict (inf_le_left : V₁ ⊓ V₂ ≤ V₁)
  have hu' := hu.restrict (inf_le_right : V₁ ⊓ V₂ ≤ V₂)
  have : Nonempty (V₁ ⊓ V₂ : X.Opens) := ⟨⟨x, h₁, h₂⟩⟩
  obtain ⟨a, ha⟩ := (hu'.isTrivializingSection_single (V₁ ⊓ V₂) le_rfl).2
    (f.app (V₁ ⊓ V₂) (L.presheaf.map (homOfLE inf_le_left).op t))
  have ha' : f.app (V₁ ⊓ V₂) (L.presheaf.map (homOfLE inf_le_left).op t) =
      a • N.presheaf.map (homOfLE inf_le_right).op u :=
    ha.symm.trans (congrArg (a • ·) (Scheme.Modules.map_map_apply N _ _ u))
  refine ⟨V₁ ⊓ V₂, ⟨h₁, h₂⟩, _, _, a, ht', hu', fun h0 ↦ hf ?_, ha'⟩
  exact eq_zero_of_app_eq_zero hN.hasFrames ht'.isTrivializingSection_single
    (ha'.trans (by rw [h0, zero_smul]))

variable [IsLocallyNoetherian X]

/-- The order of the zero of a map of line bundles at a point: what the orders of all rational
sections gain there. -/
def zeroOrder (f : L ⟶ N) (x : X) : ℕ :=
  sInf {n | ∀ (U : X.Opens) (s : Γ(L, U)), s ≠ 0 → N.orderAt (f.app U s) x = L.orderAt s x + n}

/-- Functions that are regular at a point have no pole there. -/
theorem ord_germToFunctionField_nonneg {V : X.Opens} [Nonempty V] (a : Γ(X, V)) {x : X}
    (hx : x ∈ V) : 0 ≤ Scheme.ord (X.germToFunctionField V a) x := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h := Scheme.ord_le_smul hx ha 1
  have h1 : Scheme.ord (1 : X.functionField) x = 0 := by
    rw [← map_one (X.germToFunctionField V).hom]
    exact Scheme.ord_of_isUnit isUnit_one hx
  rwa [h1, Algebra.smul_def, mul_one] at h

/-- A section has no pole at the points of its domain. -/
theorem orderAt_nonneg (hL : HasLineFrames L) {U : X.Opens} {s : Γ(L, U)} (hs : s ≠ 0) {x : X}
    (hx : x ∈ U) : 0 ≤ L.orderAt s x := by
  obtain ⟨V, hV, t, ht⟩ := hL x
  have : Nonempty (U ⊓ V : X.Opens) := ⟨⟨x, hx, hV⟩⟩
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have : Nonempty V := ⟨⟨x, hV⟩⟩
  obtain ⟨a, ha⟩ := ht.exists_eq_sum (inf_le_right : U ⊓ V ≤ V)
    (L.presheaf.map (homOfLE inf_le_left).op s)
  rw [toFibre_res, Fin.sum_univ_one] at ha
  rw [orderAt_eq_ord hL.hasFrames ht.isTrivializingSection_single hV (fun h0 ↦ hs ?_) ha]
  · exact ord_germToFunctionField_nonneg (V := U ⊓ V) _ ⟨hx, hV⟩
  · exact toFibre_injective hL.hasFrames U (by rw [ha, h0, zero_smul, map_zero])

/-- A frame has neither a zero nor a pole. -/
theorem orderAt_eq_zero_of_isTrivializingSection (hL : HasLineFrames L) {U : X.Opens} {t : Γ(L, U)}
    (ht : L.IsTrivializingSection t) {x : X} (hx : x ∈ U) : L.orderAt t x = 0 := by
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  rw [orderAt_eq_ord hL.hasFrames ht hx one_ne_zero (one_smul _ _).symm,
    ← map_one (X.germToFunctionField U).hom]
  exact Scheme.ord_of_isUnit isUnit_one hx

/-- **The order of the image** of a rational section under a map of line bundles. -/
theorem orderAt_app (hL : HasLineFrames L) (hN : HasLineFrames N) {f : L ⟶ N} (hf : f ≠ 0)
    {U : X.Opens} {s : Γ(L, U)} (hs : s ≠ 0) (x : X) :
    N.orderAt (f.app U s) x = L.orderAt s x + zeroOrder f x := by
  suffices h : ∃ n : ℕ, ∀ (U : X.Opens) (s : Γ(L, U)), s ≠ 0 →
      N.orderAt (f.app U s) x = L.orderAt s x + n from Nat.sInf_mem h U s hs
  obtain ⟨V, hx, t, u, a, ht, hu, ha, hfa⟩ := exists_coefficient hL hN hf x
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  have ha' : X.germToFunctionField V a ≠ 0 :=
    (map_ne_zero_iff _ (X.germToFunctionField_injective V)).2 ha
  refine ⟨(Scheme.ord (X.germToFunctionField V a) x).toNat, fun U s hs ↦ ?_⟩
  have := nonempty_of_ne_zero hs
  obtain ⟨c, hc, h1⟩ := exists_eq_smul_toFibre (v := toFibre L U s) ht
    ((map_ne_zero_iff _ (toFibre_injective hL.hasFrames U)).2 hs)
  rw [Int.toNat_of_nonneg (ord_germToFunctionField_nonneg a hx),
    orderAt_eq_ord hL.hasFrames ht.isTrivializingSection_single hx hc h1,
    orderAt_eq_ord hN.hasFrames hu.isTrivializingSection_single hx (mul_ne_zero hc ha') ?_,
    Scheme.ord_mul hc ha']
  rw [← fibreMap_toFibre, h1, map_smul, fibreMap_toFibre, hfa, toFibre_smul, smul_smul]

/-- An isomorphism has no zero. -/
theorem zeroOrder_eq_zero (hL : HasLineFrames L) (hN : HasLineFrames N) {f : L ⟶ N}
    {U : X.Opens} {s : Γ(L, U)} (hs : N.IsTrivializingSection (f.app U s)) {x : X} (hx : x ∈ U) :
    zeroOrder f x = 0 := by
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have h0 : f.app U s ≠ 0 := isTrivializingSection_ne_zero hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact h0 (map_zero _)
  have hf : f ≠ 0 := by
    rintro rfl
    exact h0 rfl
  have h1 := orderAt_app hL hN hf hs0 x
  rw [orderAt_eq_zero_of_isTrivializingSection hN hs hx] at h1
  have h2 := orderAt_nonneg hL hs0 hx
  omega

/-- **A map has no zero** at a point if and only if it is an isomorphism near it. -/
theorem zeroOrder_eq_zero_iff (hL : HasLineFrames L) (hN : HasLineFrames N) {f : L ⟶ N}
    (hf : f ≠ 0) (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)] :
    zeroOrder f x = 0 ↔ ∃ (U : X.Opens) (_ : x ∈ U) (s : Γ(L, U)),
      N.IsTrivializingSection (f.app U s) := by
  refine ⟨fun h ↦ ?_, fun ⟨U, hx, s, hs⟩ ↦ zeroOrder_eq_zero hL hN hs hx⟩
  obtain ⟨V, hx, t, u, a, ht, hu, ha, hfa⟩ := exists_coefficient hL hN hf x
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  have ha' : X.germToFunctionField V a ≠ 0 :=
    (map_ne_zero_iff _ (X.germToFunctionField_injective V)).2 ha
  have h1 := orderAt_app hL hN hf (isTrivializingSection_ne_zero ht.isTrivializingSection_single) x
  rw [h, orderAt_eq_zero_of_isTrivializingSection hL ht.isTrivializingSection_single hx, hfa,
    orderAt_eq_ord hN.hasFrames hu.isTrivializingSection_single hx ha' (toFibre_smul _ _)] at h1
  obtain ⟨W, hW, hWa⟩ := exists_isRationalUnit_of_pointOrder_eq_one (x := x)
    (f := Units.mk0 _ ha') (Multiplicative.toAdd.injective
      ((LanglandsStatement.ord_eq_pointOrder x _).symm.trans h1))
  have : Nonempty W := ⟨⟨x, hW⟩⟩
  obtain ⟨b, hb⟩ := hWa
  refine ⟨X.basicOpen a, (X.mem_basicOpen a x hx).2 ?_, _, isTrivializingSection_app hu hfa⟩
  have hab : X.presheaf.germ V x hx a = X.presheaf.germ W x hW b := by
    refine IsFractionRing.injective (X.presheaf.stalk x) X.functionField ?_
    rw [X.algebraMap_germ_eq_germToFunctionField, X.algebraMap_germ_eq_germToFunctionField]
    exact hb.symm
  rw [hab]
  exact b.isUnit.map (X.presheaf.germ W x hW).hom

/-- **A map has finitely many zeros** on a curve. -/
theorem finite_setOf_zeroOrder_ne_zero {k : Type u} [Field k] [IsAlgClosed k]
    (p : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve p] (hL : HasLineFrames L)
    (hN : HasLineFrames N) {f : L ⟶ N} (hf : f ≠ 0) : {x | zeroOrder f x ≠ 0}.Finite := by
  obtain ⟨V, hx, t, u, a, ht, hu, ha, hfa⟩ := exists_coefficient hL hN hf (genericPoint X)
  refine (finite_compl_of_nonempty p (X.basicOpen a) ?_).subset fun x hx ↦
    ⟨trivial, fun hxa ↦ hx (zeroOrder_eq_zero hL hN (isTrivializingSection_app hu hfa) hxa)⟩
  rw [Set.nonempty_iff_ne_empty]
  intro h
  exact ha ((basicOpen_eq_bot_iff a).1 (TopologicalSpace.Opens.ext h))

end ClassicalLanglands.CurveBridge

end
