import Canon.Lemmas.ComplementaryLemmas.HiggsForms.Coordinate

/-!
# Scaling of near points

On a scheme with a coordinate every function `l` has a scaling: a map that moves the point `y` near
`x` to the point `x + l (y - x)` near `x`.

## Main results

* `ComplementaryLemmas.HiggsForms.IsCoordinate.exists_isScaling`: scalings exist.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite

namespace ComplementaryLemmas.HiggsForms

/-- If two ring homomorphisms differ by multiples of `d`, where `d * d = 0`, and a third one is the
first plus `l` times their difference, then so it is on a localization. -/
theorem sub_eq_mul_sub_of_localization {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
    [Algebra A B] (g : A) [IsLocalization.Away g B] {x y z : B →+* R} {l d : R} (hd : d * d = 0)
    (hy : ∀ a : A, ∃ c, y (algebraMap A B a) - x (algebraMap A B a) = c * d)
    (hz : ∀ a : A, z (algebraMap A B a) - x (algebraMap A B a) =
      l * (y (algebraMap A B a) - x (algebraMap A B a))) (f : B) :
    z f - x f = l * (y f - x f) := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj g f
  rw [← map_pow] at ha
  have hu : IsUnit (algebraMap A B (g ^ n)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit g).pow n
  have ha' (w : B →+* R) : w f * w (algebraMap A B (g ^ n)) = w (algebraMap A B a) := by
    rw [← map_mul, ha]
  obtain ⟨c, hc⟩ := hy (g ^ n)
  obtain ⟨c', hc'⟩ := hy a
  have h0 : (y f - x f) * (y (algebraMap A B (g ^ n)) - x (algebraMap A B (g ^ n))) = 0 := by
    refine (hu.map y).mul_left_cancel ?_
    linear_combination (y (algebraMap A B (g ^ n)) - x (algebraMap A B (g ^ n))) *
      (ha' y - ha' x + hc') + (c' * d - x f * (y (algebraMap A B (g ^ n)) -
        x (algebraMap A B (g ^ n)) + c * d)) * hc + (c * c' - c ^ 2 * x f) * hd
  refine (hu.map z).mul_left_cancel ?_
  linear_combination ha' z + hz a - (x f + l * (y f - x f)) * hz (g ^ n) - (1 - l) * ha' x -
    l * ha' y + (l - l ^ 2) * h0

variable {k : Type u} [CommRing k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)} {x : Γ(X, ⊤)}
  {T : Over X}

/-- A ring homomorphism to the functions on a scheme comes from a map to an affine scheme. -/
theorem exists_appTop_eq {W N : Scheme.{u}} [IsAffine N] (φ : Γ(N, ⊤) →+* Γ(W, ⊤)) :
    ∃ m : W ⟶ N, ∀ g, m.appTop g = φ g := by
  refine ⟨W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) ≫ N.isoSpec.inv, fun g => ?_⟩
  have h : (W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) ≫ N.isoSpec.inv).appTop =
      CommRingCat.ofHom φ := by
    have hN : N.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(N, ⊤)).inv := by
      rw [← Iso.hom_comp_eq_id, ← Scheme.toSpecΓ_appTop, ← Scheme.Hom.comp_appTop,
        Scheme.isoSpec_inv_toSpecΓ, Scheme.Hom.id_appTop]
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Category.assoc,
      Scheme.ΓSpecIso_naturality, hN]
    exact Iso.inv_hom_id_assoc (Scheme.ΓSpecIso Γ(N, ⊤)) (CommRingCat.ofHom φ)
  rw [h]
  rfl

/-- On a scheme with a coordinate the differential of a function is a multiple of `dx`. -/
theorem IsCoordinate.exists_appTop_snd (hx : IsCoordinate p x) (a : Γ(X, ⊤)) : ∃ b : Γ(X, ⊤),
    (Scheme.diagonalNeighbourhood.snd p 1).appTop a =
      (Scheme.diagonalNeighbourhood.fst p 1).appTop a +
        (Scheme.diagonalNeighbourhood.fst p 1).appTop b * dx p x := by
  have := hx.isAffine
  obtain ⟨⟨a', b⟩, hab⟩ := hx.bijective.2 ((Scheme.diagonalNeighbourhood.snd p 1).appTop a)
  have hd : (Scheme.diagonalNeighbourhood.diag p 1).appTop (dx p x) = 0 := by
    rw [dx, map_sub, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      ← Scheme.Hom.comp_appTop, Scheme.diagonalNeighbourhood.diag_snd,
      Scheme.diagonalNeighbourhood.diag_fst, sub_self]
  have h := congrArg (Scheme.diagonalNeighbourhood.diag p 1).appTop hab
  simp only [map_add, map_mul, hd, mul_zero, add_zero] at h
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← Scheme.Hom.comp_appTop, Scheme.diagonalNeighbourhood.diag_snd,
    Scheme.diagonalNeighbourhood.diag_fst] at h
  obtain rfl : a' = a := by simpa using h
  exact ⟨b, hab.symm⟩

variable (p) in
theorem appTop_snd_fst (a : Γ(X, ⊤)) : (snd T (nearPoints p)).left.appTop
    ((Scheme.diagonalNeighbourhood.fst p 1).appTop a) = (T ⊗ nearPoints p).hom.appTop a := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
  exact congrArg (fun f => f.appTop a) (Over.w (snd T (nearPoints p)))

/-- On a scheme with a coordinate, for every function `l` there is a map that multiplies the
differentials of functions by `l`. -/
theorem IsCoordinate.exists_scaling_functions (hx : IsCoordinate p x) (l : Γ(T.left, ⊤)) :
    ∃ m : T ⊗ nearPoints p ⟶ nearPoints p, ∀ a : Γ(X, ⊤),
      (m.left ≫ Scheme.diagonalNeighbourhood.snd p 1).appTop a - (T ⊗ nearPoints p).hom.appTop a =
      (fst T (nearPoints p)).left.appTop l * (((snd T (nearPoints p)).left ≫
        Scheme.diagonalNeighbourhood.snd p 1).appTop a - (T ⊗ nearPoints p).hom.appTop a) := by
  let x1 := Scheme.diagonalNeighbourhood.fst p 1
  let e := Equiv.ofBijective _ hx.bijective
  let ψ (ab : Γ(X, ⊤) × Γ(X, ⊤)) : Γ((T ⊗ nearPoints p).left, ⊤) :=
    (T ⊗ nearPoints p).hom.appTop ab.1 + (fst T (nearPoints p)).left.appTop l *
      (T ⊗ nearPoints p).hom.appTop ab.2 * (snd T (nearPoints p)).left.appTop (dx p x)
  have hs {g} (a b : Γ(X, ⊤)) (h : g = x1.appTop a + x1.appTop b * dx p x) : e.symm g = (a, b) :=
    e.symm_apply_eq.2 h
  let φ : Γ(Scheme.diagonalNeighbourhood p 1, ⊤) →+* Γ((T ⊗ nearPoints p).left, ⊤) :=
    { toFun g := ψ (e.symm g)
      map_one' := by
        rw [hs 1 0 (by simp)]
        simp [ψ]
      map_zero' := by
        rw [hs 0 0 (by simp)]
        simp [ψ]
      map_mul' g h := by
        obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective g
        obtain ⟨⟨c, d⟩, rfl⟩ := e.surjective h
        rw [e.symm_apply_apply, e.symm_apply_apply, hs (a * c) (a * d + b * c) (by
          change (x1.appTop a + x1.appTop b * dx p x) * (x1.appTop c + x1.appTop d * dx p x) = _
          rw [map_mul, map_add, map_mul, map_mul]
          linear_combination x1.appTop b * x1.appTop d * hx.dx_mul_dx)]
        simp only [ψ, map_mul, map_add]
        linear_combination -((fst T (nearPoints p)).left.appTop l ^ 2 *
          (T ⊗ nearPoints p).hom.appTop b * (T ⊗ nearPoints p).hom.appTop d) *
            hx.snd_dx_mul_self (T := T)
      map_add' g h := by
        obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective g
        obtain ⟨⟨c, d⟩, rfl⟩ := e.surjective h
        rw [e.symm_apply_apply, e.symm_apply_apply, hs (a + c) (b + d) (by
          change (x1.appTop a + x1.appTop b * dx p x) + (x1.appTop c + x1.appTop d * dx p x) = _
          rw [map_add, map_add]
          ring)]
        simp only [ψ, map_add]
        ring }
  have := hx.isAffine
  have := hx.isAffine_near
  obtain ⟨m, hm⟩ := exists_appTop_eq φ
  have hw : m ≫ x1 = (T ⊗ nearPoints p).hom := by
    refine ext_of_isAffine ?_
    ext a
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hm]
    change ψ (e.symm (x1.appTop a)) = _
    rw [hs a 0 (by simp)]
    simp [ψ]
  refine ⟨Over.homMk m hw, fun a => ?_⟩
  obtain ⟨b, hb⟩ := hx.exists_appTop_snd a
  have hz : (m ≫ Scheme.diagonalNeighbourhood.snd p 1).appTop a = ψ (a, b) := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hm]
    exact congrArg ψ (hs a b hb)
  refine (congrArg (· - _) hz).trans ?_
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hb, map_add, map_mul, appTop_snd_fst,
    appTop_snd_fst]
  simp only [ψ]
  ring

/-- If `r` and `r'` differ by a multiple of `d`, where `d * d = 0`, then `r'` does not vanish where
`r` does not. -/
theorem basicOpen_le_of_sub_eq {W : Scheme.{u}} {r r' c d : Γ(W, ⊤)} (hd : d * d = 0)
    (h : r' - r = c * d) : W.basicOpen r ≤ W.basicOpen r' := by
  intro v hv
  have hT : v ∈ (⊤ : W.Opens) := trivial
  have h0 : W.evaluation ⊤ v hT d = 0 := by
    refine mul_self_eq_zero.1 ?_
    rw [← map_mul, hd, map_zero]
  have e : r' = r + c * d := by linear_combination h
  refine (W.evaluation_ne_zero_iff_mem_basicOpen v hT r').1 ?_
  rw [e, map_add, map_mul, h0, mul_zero, add_zero]
  exact (W.evaluation_ne_zero_iff_mem_basicOpen v hT r).2 hv

/-- On a scheme with a coordinate every function has a scaling. -/
theorem IsCoordinate.exists_isScaling (hx : IsCoordinate p x) (l : Γ(T.left, ⊤)) :
    ∃ m : T ⊗ nearPoints p ⟶ nearPoints p, IsScaling p l m := by
  obtain ⟨m, hm⟩ := hx.exists_scaling_functions l
  have := hx.isAffine
  refine ⟨m, fun U V hU hV hW f => ?_⟩
  let W := (T ⊗ nearPoints p).left
  let q : W ⟶ X := (T ⊗ nearPoints p).hom
  let y : W ⟶ X := (snd T (nearPoints p)).left ≫ Scheme.diagonalNeighbourhood.snd p 1
  let z : W ⟶ X := m.left ≫ Scheme.diagonalNeighbourhood.snd p 1
  let d : Γ(W, ⊤) := (snd T (nearPoints p)).left.appTop (dx p x)
  have hy (a : Γ(X, ⊤)) : ∃ c, y.appTop a - q.appTop a = c * d := by
    obtain ⟨b, hb⟩ := hx.exists_appTop_snd a
    refine ⟨q.appTop b, ?_⟩
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hb, map_add, map_mul, appTop_snd_fst,
      appTop_snd_fst, add_sub_cancel_left]
  have hz (a : Γ(X, ⊤)) : ∃ c, z.appTop a - q.appTop a = c * d := by
    obtain ⟨c, hc⟩ := hy a
    exact ⟨(fst T (nearPoints p)).left.appTop l * c, (hm a).trans (by rw [mul_assoc, ← hc])⟩
  have hd : d * d = 0 := hx.snd_dx_mul_self
  choose s hs hs' using fun v : V => (isAffineOpen_top X).exists_basicOpen_le
    ⟨q v.1, hU v.2⟩ trivial
  refine TopCat.Sheaf.eq_of_locally_eq' W.sheaf (fun v : V => V ⊓ q ⁻¹ᵁ X.basicOpen (s v)) V
    (fun v => homOfLE inf_le_left) (fun v hv => ?_) _ _ fun v => ?_
  · exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨v, hv⟩, hv, hs' ⟨v, hv⟩⟩
  · let V' : W.Opens := V ⊓ q ⁻¹ᵁ X.basicOpen (s v)
    have hq' : V' ≤ q ⁻¹ᵁ X.basicOpen (s v) := inf_le_right
    have hle (w : W ⟶ X) (h : ∃ c, w.appTop (s v) - q.appTop (s v) = c * d) :
        V' ≤ w ⁻¹ᵁ X.basicOpen (s v) := by
      obtain ⟨c, hc⟩ := h
      refine hq'.trans ?_
      rw [Scheme.preimage_basicOpen_top, Scheme.preimage_basicOpen_top]
      exact basicOpen_le_of_sub_eq hd hc
    have hy' := hle y (hy _)
    have hz' := hle z (hz _)
    have hr (w : W ⟶ X) (h : V ≤ w ⁻¹ᵁ U) (h' : V' ≤ w ⁻¹ᵁ X.basicOpen (s v)) :
        W.presheaf.map (homOfLE inf_le_left : V' ⟶ V).op (w.appLE U V h f) =
          (w.appLE _ V' h').hom (X.presheaf.map (homOfLE (hs v)).op f) := by
      rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
      exact congrArg (fun φ => φ.hom f) (Scheme.Hom.map_appLE w h' (homOfLE (hs v)).op).symm
    have ha (w : W ⟶ X) (h' : V' ≤ w ⁻¹ᵁ X.basicOpen (s v)) (a : Γ(X, ⊤)) :
        (w.appLE _ V' h').hom (algebraMap Γ(X, ⊤) Γ(X, X.basicOpen (s v)) a) =
          W.presheaf.map (homOfLE le_top : V' ⟶ ⊤).op (w.appTop a) :=
      congrArg (fun φ => φ.hom a) (Scheme.Hom.map_appLE w h' (homOfLE le_top).op)
    have key := sub_eq_mul_sub_of_localization (A := Γ(X, ⊤)) (B := Γ(X, X.basicOpen (s v))) (s v)
      (x := (q.appLE _ V' hq').hom) (y := (y.appLE _ V' hy').hom) (z := (z.appLE _ V' hz').hom)
      (l := W.presheaf.map (homOfLE le_top).op ((fst T (nearPoints p)).left.appTop l))
      (d := W.presheaf.map (homOfLE le_top).op d) (by rw [← map_mul, hd, map_zero])
      (fun a => ?_) (fun a => ?_) (X.presheaf.map (homOfLE (hs v)).op f)
    · rw [← hr z hW, ← hr y hV, ← hr q hU, ← map_sub, ← map_sub] at key
      refine key.trans ?_
      have hl (w : W ⟶ T.left) (h : V ≤ w ⁻¹ᵁ ⊤) :
          W.presheaf.map (homOfLE inf_le_left : V' ⟶ V).op (w.appLE ⊤ V h l) =
            W.presheaf.map (homOfLE le_top).op (w.appTop l) := by
        rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
        rfl
      rw [← hl _ le_top, ← map_mul]
      rfl
    · obtain ⟨c, hc⟩ := hy a
      exact ⟨W.presheaf.map (homOfLE le_top).op c, by rw [ha, ha, ← map_sub, hc, map_mul]⟩
    · rw [ha, ha, ha, ← map_sub, ← map_sub, ← map_mul]
      exact congrArg _ (hm a)

end ComplementaryLemmas.HiggsForms
