/-
The state space of standard handlebodies in space in the two parts of the library.
-/
import Canon.Bridge.Proofs.Export.TQFT.LongitudeBands
import Canon.Bridge.Proofs.Export.TQFT.OuterLinks
import Canon.Bridge.Proofs.Manifold.OrientationConstructions
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Skein.ModuleHom
import Canon.Bridge.Proofs.Skein.SpaceBracket
import Canon.Bridge.Proofs.Skein.Triple
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutSign
import Canon.Export.TQFT.StandardStateSpace
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.Skein.Functoriality

/-!
# The state spaces of standard handlebodies in space

The standard handlebodies of the two parts of the library are one open set of space.  Thickening links gives
a bijection of the state spaces: a link outside has cores outside, and the links off the closed
handlebodies suffice for the radical.

## Main results

* `Export.standardHandlebodyUnion_eq`: the two open sets are equal.
* `Export.exists_linearEquiv_standardStateSpace`: the bijection of the state spaces.
* `Export.neg_one_pow_sum_holeWinding`: the parities of winding about the holes agree.
* `Export.adds_longitude`: an operator adding vertical bands adds the longitudes.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Export

open Canon Canon.BHMVPlanar Skein.OtherBridge

variable {genera : List ℕ}

/-- The standard handlebodies of the two parts of the library are one open set. -/
theorem standardHandlebodyUnion_eq (genera : List ℕ) :
    standardHandlebodyUnion genera = standardHandlebodies genera := by
  refine TopologicalSpace.Opens.ext (Set.ext fun p => mem_standardHandlebodyUnion.trans ?_)
  show _ ↔ ∃ k : Fin genera.length, _
  refine exists_congr fun k => ?_
  have e : spacePlaneCoord p = Canon.planeCoord p := by
    rw [planeCoord_apply]; rfl
  rw [e]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by linarith [h3.1], by linarith [h3.2]⟩, h1, h2⟩
  · rintro ⟨h3, h1, h2⟩
    exact ⟨h1, h2, ⟨by linarith [h3.1], by linarith [h3.2]⟩⟩

/-- A link of the standard handlebodies is a link of the same set of space in either part of the library's
description of them. -/
theorem exists_link_standardHandlebodies
    (V : Skein.FramedLink (𝓡 3) (standardHandlebodyUnion genera)) :
    ∃ W : Skein.FramedLink (𝓡 3) (standardHandlebodies genera),
      Subtype.val '' (W : Set (standardHandlebodies genera)) =
        Subtype.val '' (V : Set (standardHandlebodyUnion genera)) := by
  suffices ∀ U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)), standardHandlebodyUnion
      genera = U →
      ∃ W : Skein.FramedLink (𝓡 3) U,
        Subtype.val '' (W : Set U) = Subtype.val '' (V : Set (standardHandlebodyUnion genera)) from
    this _ (standardHandlebodyUnion_eq genera)
  rintro _ rfl
  exact ⟨V, rfl⟩

/-- A thickening of the union of a link of an open set of space with a link outside, whose bands
are given. -/
theorem exists_thickening_union_bands {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (L : Canon.FramedLink (𝓡 3) U) {K : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    {c : Fin K.numComponents → ℝ × ℝ → (EuclideanSpace ℝ (Fin 3))} (hc : IsGermOf K c)
    {r : ℝ} (hr : 0 < r) (hcf : Skein.IsBandFamily (𝓡 3) (Skein.thinBand r c))
    (hdU : Disjoint (U : Set (EuclideanSpace ℝ (Fin 3))) (Skein.bandSet (Skein.thinBand r c)))
    (himm : ∀ x : U, Injective (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U →
        (EuclideanSpace ℝ (Fin 3))) x))
    (h : Disjoint (L.map contMDiff_subtype_val Subtype.val_injective himm).image K.image) :
    ∃ (V : Skein.FramedLink (𝓡 3) U) (W : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
      linkClass L = Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) U) V ∧
      (W : Set (EuclideanSpace ℝ (Fin 3))) = Subtype.val '' (V : Set U) ∪ Skein.bandSet
          (Skein.thinBand r c) ∧
      linkClass ((L.map contMDiff_subtype_val Subtype.val_injective himm).union K h) =
        Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) (EuclideanSpace ℝ (Fin 3))) W := by
  obtain ⟨b, hb⟩ := exists_isGermOf (L := L) fun _ _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨η, hη, hfam⟩ := exists_pos_forall_isBandFamily hb.1
  have hfam := hfam η hη le_rfl
  let V : Skein.FramedLink (𝓡 3) U := ⟨Skein.bandSet (Skein.thinBand η b), _, _, hfam, rfl⟩
  have hjs : Skein.bandSet (fun i p => (Subtype.val (Skein.thinBand η b i p) :
      (EuclideanSpace ℝ (Fin 3)))) =
      Subtype.val '' (V : Set U) :=
    Skein.bandSet_comp Subtype.val (Skein.thinBand η b)
  have hdis : Disjoint (Skein.bandSet fun i p => (Subtype.val (Skein.thinBand η b i p) :
      (EuclideanSpace ℝ (Fin 3))))
      (Skein.bandSet (Skein.thinBand r c)) := by
    rw [hjs]
    exact hdU.mono_left (by rintro _ ⟨x, -, rfl⟩; exact x.2)
  have hWfam := (hfam.comp_of_preserves contMDiff_subtype_val Subtype.val_injective
    ((Manifold.Orientation.euclidean 3).restrictOpens_preserves U)).append hcf hdis
  let W : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := ⟨_, _, _, hWfam, rfl⟩
  refine ⟨V, W, (linkClass_eq_germClass hb).trans (germClass_eq hb.1 hη hfam V rfl),
    (Skein.bandSet_append _ _).trans (congrArg₂ (· ∪ ·) hjs rfl), ?_⟩
  have hu := (hb.map contMDiff_subtype_val Subtype.val_injective himm).union hc h
  rw [linkClass_eq_germClass hu]
  set a : Fin (L.numComponents + K.numComponents) → ℝ :=
    Fin.append (fun _ => η) fun _ => r with ha
  have hpos : ∀ i : Fin (L.numComponents + K.numComponents), 0 < a i := fun i => by
    induction i using Fin.addCases <;> simp [ha, hη, hr]
  rw [← germClass_scale hu.1 (a := a) hpos]
  have e : (fun (i : Fin (L.numComponents + K.numComponents)) (p : ℝ × ℝ) =>
      Fin.append (fun i => (Subtype.val : U → (EuclideanSpace ℝ (Fin 3))) ∘ b i) c i (p.1, a i *
          p.2)) =
      Fin.append (fun i p => (Subtype.val (Skein.thinBand η b i p) : (EuclideanSpace ℝ (Fin 3))))
        (Skein.thinBand r c) := by
    funext i ⟨s, t⟩
    induction i using Fin.addCases <;> simp [ha, Skein.thinBand_apply]
  exact (congrArg germClass e).trans (germClass_eq_of_isBandFamily hWfam W rfl)

variable (genera) (R : Type*) [CommRing R] (A : Rˣ)

/-- **The state spaces correspond**: thickening links gives a linear bijection. -/
theorem exists_linearEquiv_standardStateSpace :
    ∃ Θ : bhmvStateSpace R A genera ≃ₗ[R] StandardStateSpace genera R A,
      ∀ L V (W : Skein.FramedLink (𝓡 3) (standardHandlebodies genera)),
        linkClass L = Quotient.mk
          (Skein.FramedLink.isotopySetoid (𝓡 3) (standardHandlebodyUnion genera)) V →
        Subtype.val '' (W : Set (standardHandlebodies genera)) =
          Subtype.val '' (V : Set (standardHandlebodyUnion genera)) →
        Θ (bhmvStateSpace.vector R A L) = StandardStateSpace.ofLink R A W := by
  let oE := Manifold.Orientation.euclidean 3
  let o₀ := standardHandlebodyOrientation genera
  have key : ∀ U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)), standardHandlebodyUnion
      genera = U →
      ∃ Φ : Canon.SkeinModule o₀ R A →ₗ[R] Skein.SkeinModule (oE.restrictOpens U) R A,
        Surjective Φ ∧
        (∀ L V (W : Skein.FramedLink (𝓡 3) U),
          linkClass L = Quotient.mk
            (Skein.FramedLink.isotopySetoid (𝓡 3) (standardHandlebodyUnion genera)) V →
          Subtype.val '' (W : Set U) =
            Subtype.val '' (V : Set (standardHandlebodyUnion genera)) →
          Φ (Canon.SkeinModule.mk o₀ R A L) = Skein.SkeinModule.mk (oE.restrictOpens U) R A W) ∧
        ∀ x, x ∈ pairingRadical R A (contMDiff_subtype_val (I := 𝓡 3)
            (U := standardHandlebodyUnion genera)) Subtype.val_injective
            (isOrientationPreserving_standardHandlebodyOrientation genera) ↔
          Φ x ∈ ⨅ (V : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (_ : Disjoint (U : Set
              (EuclideanSpace ℝ (Fin 3))) (V : Set (EuclideanSpace ℝ (Fin 3)))),
            LinearMap.ker (Skein.SkeinModule.unionRight (oE.restrictOpens U) oE R A
              Subtype.val V) := by
    rintro _ rfl
    have e₁ : (oE.restrictOpens (standardHandlebodyUnion genera)).toOther = o₀ := by
      rw [Manifold.Orientation.toOther_restrictOpens, Manifold.Orientation.toOther_euclidean]
      rfl
    obtain ⟨Φ, hΦs, hΦ⟩ : ∃ Φ : Canon.SkeinModule o₀ R A →ₗ[R]
        Skein.SkeinModule (oE.restrictOpens (standardHandlebodyUnion genera)) R A, Surjective Φ ∧
          ∀ K U, linkClass K = Quotient.mk _ U →
            Φ (Canon.SkeinModule.mk _ R A K) = Skein.SkeinModule.mk _ R A U := by
      rw [← e₁]
      exact exists_hom_of_triple _ R A
        fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL
          (isInterior_of_boundarylessManifold LA) (isInterior_of_boundarylessManifold LB) h
    let Ψ : Canon.SkeinModule (standardOrientation 3) R A →ₗ[R] Skein.SkeinModule oE R A :=
      (spaceEquivOther A).toLinearMap
    have hΨ : ∀ K U, linkClass K = Quotient.mk _ U →
        Ψ (Canon.SkeinModule.mk _ R A K) = Skein.SkeinModule.mk oE R A U :=
      fun K U h => spaceEquivOther_mk A h
    -- pairing with given bands outside in the two parts of the library
    have pair : ∀ {K : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))} {c : Fin
        K.numComponents → ℝ × ℝ → (EuclideanSpace ℝ (Fin 3))}
        {r : ℝ}, IsGermOf K c → 0 < r → Skein.IsBandFamily (𝓡 3) (Skein.thinBand r c) →
        Disjoint (standardHandlebodyUnion genera : Set (EuclideanSpace ℝ (Fin 3)))
          (Skein.bandSet (Skein.thinBand r c)) →
        ∀ (hK : Disjoint K.image
          (range (Subtype.val : standardHandlebodyUnion genera → (EuclideanSpace ℝ (Fin 3)))))
          (V : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))), (V : Set
              (EuclideanSpace ℝ (Fin 3))) = Skein.bandSet (Skein.thinBand r c) → ∀ x,
        Skein.SkeinModule.unionRight (oE.restrictOpens (standardHandlebodyUnion genera)) oE R A
            Subtype.val V (Φ x) =
          Ψ (Canon.SkeinModule.unionMap R A (contMDiff_subtype_val (I := 𝓡 3)
            (U := standardHandlebodyUnion genera)) Subtype.val_injective
            (isOrientationPreserving_standardHandlebodyOrientation genera) K hK x) := by
      intro K c r hc hr hcf hdU hK V hV x
      refine LinearMap.congr_fun (Canon.SkeinModule.hom_ext
        (g := (Skein.SkeinModule.unionRight (oE.restrictOpens (standardHandlebodyUnion genera))
          oE R A Subtype.val V).comp Φ)
        (h := Ψ.comp (Canon.SkeinModule.unionMap R A (contMDiff_subtype_val (I := 𝓡 3)
          (U := standardHandlebodyUnion genera)) Subtype.val_injective
          (isOrientationPreserving_standardHandlebodyOrientation genera) K hK)) fun L => ?_) x
      obtain ⟨V', W, hV', hW, hWc⟩ := exists_thickening_union_bands L hc hr hcf hdU
        (isOrientationPreserving_standardHandlebodyOrientation genera).injective_mfderiv
        (L.disjoint_image_map _ _ _ hK)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Canon.SkeinModule.unionMap_mk, hΦ L V' hV',
        hΨ _ W hWc]
      exact Skein.SkeinModule.unionRight_mk_of_coe_eq contMDiff_subtype_val Subtype.val_injective
        (oE.restrictOpens_preserves _) (by rwa [Subtype.range_coe, hV]) (by rw [hW, hV])
    refine ⟨Φ, hΦs, fun L V W hV hW => ?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · rw [hΦ L V hV, Skein.FramedLink.ext (Subtype.val_injective.image_injective hW)]
    · simp only [Submodule.mem_iInf, LinearMap.mem_ker]
      intro V hV
      obtain ⟨n, b, hb, hbV⟩ := V.exists_bands
      obtain ⟨hband, hg⟩ := exists_isGermOf_of_isBandGerm hb.isBandGerm
      have hK : Disjoint (Canon.FramedLink.image ⟨n, _, hband⟩)
          (range (Subtype.val : standardHandlebodyUnion genera → (EuclideanSpace ℝ (Fin 3)))) := by
        rw [Subtype.range_coe, disjoint_left]
        intro y hy hyU
        obtain ⟨i, t, rfl⟩ := Canon.FramedLink.mem_image.1 hy
        refine disjoint_left.1 hV hyU (hbV.superset ?_)
        exact ⟨i, t, 0, by simp, hg.core i t⟩
      rw [pair hg one_pos (by rwa [Skein.thinBand_one]) (by rwa [Skein.thinBand_one, ← hbV]) hK V
        (by rwa [Skein.thinBand_one]) x, mem_pairingRadical.1 hx, map_zero]
    · refine mem_pairingRadical_of_disjoint_closure fun K hK hKc => ?_
      obtain ⟨b, hb⟩ := exists_isGermOf (L := K) fun _ _ => BoundarylessManifold.isInteriorPoint
      obtain ⟨δ, hδ, hδU⟩ := exists_pos_forall_bandSet_thinBand_subset
        (fun i => (hb.1.1 i).continuous) hb.1.2.1
        (isClosed_closure.isOpen_compl (s := closure (standardHandlebodyUnion genera : Set
            (EuclideanSpace ℝ (Fin 3)))))
        (fun i s => disjoint_left.1 hKc (by rw [hb.core]; exact K.proj_band_mem_image i s))
      obtain ⟨ε, hε, hfam⟩ := exists_pos_forall_isBandFamily hb.1
      set η := min ε δ
      have hη : 0 < η := lt_min hε hδ
      have hf := hfam η hη (min_le_left _ _)
      let V : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := ⟨Skein.bandSet (Skein.thinBand
          η b), _, _, hf, rfl⟩
      have hdV : Disjoint (standardHandlebodyUnion genera : Set (EuclideanSpace ℝ (Fin 3))) (V :
          Set (EuclideanSpace ℝ (Fin 3))) :=
        disjoint_left.2 fun y hy hyV => hδU η hη (min_le_right _ _) hyV (subset_closure hy)
      have h1 := pair hb hη hf hdV hK V rfl x
      simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hx
      rw [hx V hdV] at h1
      have hinj : Injective Ψ := (spaceEquivOther A).injective
      exact hinj (h1.symm.trans (map_zero _).symm)
  obtain ⟨Φ, hΦs, hΦ, hker⟩ := key _ (standardHandlebodyUnion_eq genera)
  let θ : Canon.SkeinModule o₀ R A →ₗ[R] StandardStateSpace genera R A :=
    (StandardStateSpace.radical genera R A).mkQ.comp Φ
  have hθ : LinearMap.ker θ = pairingRadical R A (contMDiff_subtype_val (I := 𝓡 3)
      (U := standardHandlebodyUnion genera)) Subtype.val_injective
      (isOrientationPreserving_standardHandlebodyOrientation genera) := by
    ext x
    rw [LinearMap.mem_ker, hker]
    refine (Submodule.Quotient.mk_eq_zero _).trans ?_
    simp only [StandardStateSpace.radical, StandardStateSpace.pairing_eq_unionRight]
    rfl
  refine ⟨(Submodule.quotEquivOfEq _ _ hθ.symm).trans
    (θ.quotKerEquivOfSurjective ((Submodule.mkQ_surjective _).comp hΦs)), fun L V W hV hW => ?_⟩
  refine Eq.trans ?_ (congrArg (StandardStateSpace.radical genera R A).mkQ (hΦ L V W hV hW))
  rfl

variable {genera} {R A}

/-- **The parities of winding agree.**  For any core curves of a thickening of a link the parity
of the winding about a hole is the sign of the winding of the link. -/
theorem neg_one_pow_sum_holeWinding (q : Hole genera)
    {L : Canon.FramedLink (𝓡 3) (standardHandlebodyUnion genera)}
    {V : Skein.FramedLink (𝓡 3) (standardHandlebodyUnion genera)}
    (hV : linkClass L =
      Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) (standardHandlebodyUnion genera)) V)
    {W : Skein.FramedLink (𝓡 3) (standardHandlebodies genera)}
    (hW : Subtype.val '' (W : Set (standardHandlebodies genera)) =
      Subtype.val '' (V : Set (standardHandlebodyUnion genera)))
    {n : ℕ} {c : Fin n → C(Circle, standardHandlebodies genera)} (hc : W.HasCores c) :
    (-1 : ℤˣ) ^ ∑ i, holeWinding q.1 q.2 (c i) = L.windingSign (holeAngle q) := by
  obtain ⟨c', hc', hcc⟩ : ∃ c' : Fin n → C(Circle, standardHandlebodyUnion genera),
      V.HasCores c' ∧ ∀ i z, (c i z : (EuclideanSpace ℝ (Fin 3))) = (c' i z :
          (EuclideanSpace ℝ (Fin 3))) := by
    suffices ∀ U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)), standardHandlebodyUnion
        genera = U →
        ∀ (W : Skein.FramedLink (𝓡 3) U) (c : Fin n → C(Circle, U)),
          Subtype.val '' (W : Set U) = Subtype.val '' (V : Set (standardHandlebodyUnion genera)) →
          W.HasCores c → ∃ c' : Fin n → C(Circle, standardHandlebodyUnion genera),
            V.HasCores c' ∧ ∀ i z, (c i z : (EuclideanSpace ℝ (Fin 3))) = (c' i z :
                (EuclideanSpace ℝ (Fin 3))) from
      this _ (standardHandlebodyUnion_eq genera) W c hW hc
    rintro _ rfl W c hW hc
    obtain rfl := Skein.FramedLink.ext (Subtype.val_injective.image_injective hW)
    exact ⟨c, hc, fun _ _ => rfl⟩
  let σ : C(Circle, standardHandlebodyUnion genera) → ℤˣ := fun d =>
    Canon.loopSign fun t => holeAngle q (d (Circle.exp (2 * Real.pi * t)))
  have hper : ∀ d : C(Circle, standardHandlebodyUnion genera),
      Periodic (fun t => holeAngle q (d (Circle.exp (2 * Real.pi * t)))) 1 := fun d t => by
    simp [mul_add, Circle.exp_add, Circle.exp_two_pi]
  have hhom : ∀ d e : C(Circle, standardHandlebodyUnion genera), d.Homotopic e → σ d = σ e := by
    rintro d e ⟨H⟩
    have hG : Continuous fun p : ℝ × ℝ => holeAngle q
        (H (Set.projIcc 0 1 zero_le_one p.1, Circle.exp (2 * Real.pi * p.2))) :=
      (continuous_holeAngle q).comp (H.continuous.comp
        ((continuous_projIcc.comp continuous_fst).prodMk (by fun_prop)))
    have h01 := Canon.loopSign_eq_of_homotopy hG (fun s t => by
      simp [mul_add, Circle.exp_add, Circle.exp_two_pi]) 0 1
    simpa [σ, Set.projIcc_left, Set.projIcc_right] using h01
  have hinv : ∀ d : C(Circle, standardHandlebodyUnion genera),
      σ (d.comp Circle.invMap) = σ d := fun d => by
    refine Eq.trans ?_ (Canon.loopSign_comp_neg
      ((continuous_holeAngle q).comp (d.continuous.comp (by fun_prop))) (hper d))
    refine congrArg Canon.loopSign (funext fun t => ?_)
    simp [Circle.invMap_apply, ← Circle.exp_neg, mul_neg]
  -- one curve
  have hone : ∀ i, (-1 : ℤˣ) ^ holeWinding q.1 q.2 (c i) = σ (c' i) := by
    intro i
    set S := {z : Circle | (c i z : (EuclideanSpace ℝ (Fin 3))) 2 ∈ Ioo (2 * (q.1 : ℕ) : ℝ) (2 *
        (q.1 : ℕ) + 1)} with hS
    have hcont : Continuous fun z => (c i z : (EuclideanSpace ℝ (Fin 3))) 2 :=
      (PiLp.continuous_apply 2 _ 2).comp (continuous_subtype_val.comp (c i).continuous)
    have hclopen : IsClopen S := by
      have : S = {z : Circle | (c i z : (EuclideanSpace ℝ (Fin 3))) 2 ∈
          Icc (2 * (q.1 : ℕ) : ℝ) (2 * (q.1 : ℕ) + 1)} := by
        ext z
        refine ⟨fun h => Ioo_subset_Icc_self h, fun h => ?_⟩
        obtain ⟨k, hk, -, -⟩ := (c i z).2
        have h1 : ((k : ℕ) : ℝ) < (((q.1 : ℕ) + 1 : ℕ) : ℝ) := by push_cast; linarith [hk.1, h.2]
        have h2 : ((q.1 : ℕ) : ℝ) < (((k : ℕ) + 1 : ℕ) : ℝ) := by push_cast; linarith [hk.2, h.1]
        obtain rfl : k = q.1 := Fin.ext (by
          have := Nat.cast_lt.1 h1
          have := Nat.cast_lt.1 h2
          omega)
        exact hk
      exact ⟨this ▸ isClosed_Icc.preimage hcont, isOpen_Ioo.preimage hcont⟩
    rcases isClopen_iff.1 hclopen with h | h
    · have hno : ∀ z, z ∉ S := fun z hz => by rw [h] at hz; exact hz
      have hzero : holeWinding q.1 q.2 (c i) = 0 := dif_neg fun hall => hno 1 (hall 1)
      have hangle : ∀ z, holeAngle q (c' i z) = 1 := fun z => Subtype.ext (by
        have : holeVec q (c' i z) = 1 := if_neg fun hz => hno z (by
          rw [← hcc] at hz
          exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
        simp [holeAngle, this])
      rw [hzero, zpow_zero]
      refine (Canon.loopSign_eq_negOnePow (Canon.hasLogShift_of_angle (θ := fun _ => 0) (k := 0)
        continuous_const (fun t => by simp [hangle]) fun t => by simp)).symm
    · have hall : ∀ z, z ∈ S := fun z => h ▸ mem_univ z
      have hall' : ∀ z, (c i z : (EuclideanSpace ℝ (Fin 3))) 2 ∈ Ioo (2 * (q.1 : ℕ) : ℝ) (2 *
          (q.1 : ℕ) + 1) := hall
      rw [holeWinding, dif_pos hall']
      set f := Circle.unitDirection ⟨fun z => spacePlaneCoord (c i z :
          (EuclideanSpace ℝ (Fin 3))) - 3 * ((q.2 : ℕ) + 1), _⟩ _
      have hf : ∀ z, f z = holeAngle q (c' i z) := fun z => Subtype.ext (by
        have hz : (c' i z : (EuclideanSpace ℝ (Fin 3))) 2 - 2 * ((q.1 : ℕ) : ℝ) ∈ Ioo (0 : ℝ) 1
            := by
          rw [← hcc]
          exact ⟨by linarith [(hall z).1], by linarith [(hall z).2]⟩
        have hv : holeVec q (c' i z) =
            spacePlaneCoord (c i z : (EuclideanSpace ℝ (Fin 3))) - 3 * ((q.2 : ℕ) + 1) := by
          rw [holeVec, if_pos hz, hcc, planeCoord_apply, holeX]
          push_cast
          rfl
        simp [f, holeAngle, hv, Circle.coe_unitDirection])
      obtain ⟨F, hF, hFl⟩ := Canon.exists_continuous_circleExp_lift
        (f.continuous.comp Circle.exp.continuous)
      have hd := Circle.lift_add_two_pi hF hFl
      refine Eq.trans ?_ (Canon.loopSign_eq_negOnePow (Canon.hasLogShift_of_angle
        (θ := fun t => F (2 * Real.pi * t)) (k := Circle.degree f) (by fun_prop)
        (fun t => (hFl _).trans (hf _)) fun t => ?_)).symm
      · rfl
      · rw [mul_add, mul_one, hd]
  -- the cores of the thickening
  obtain ⟨b, hb⟩ := exists_isGermOf (L := L) fun _ _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨η, hη, hfam⟩ := exists_pos_forall_isBandFamily hb.1
  have hfam := hfam η hη le_rfl
  let K : Skein.FramedLink (𝓡 3) (standardHandlebodyUnion genera) := ⟨_, _, _, hfam, rfl⟩
  have hKV : V.IsotopicB K := Quotient.exact
    (hV.symm.trans ((linkClass_eq_germClass hb).trans (germClass_eq hb.1 hη hfam K rfl)))
  obtain ⟨e, he⟩ := hc'.exists_equiv_homotopic_of_isotopic hKV
    (Skein.FramedLink.hasCores_coreLoop hfam (L := K) rfl)
  have hsum : ∀ (s : Finset (Fin n)) (w : Fin n → ℤ),
      (-1 : ℤˣ) ^ ∑ i ∈ s, w i = ∏ i ∈ s, (-1 : ℤˣ) ^ w i := fun s w => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, zpow_add, ih]
  rw [hsum, Canon.FramedLink.windingSign]
  refine Fintype.prod_equiv e _ _ fun i => (hone i).trans ?_
  have hk : σ (hfam.coreLoop (e i)) =
      Canon.loopSign fun t => holeAngle q (L.curve (e i) t) :=
    congrArg Canon.loopSign (funext fun t => congrArg (holeAngle q) (by
      rw [hfam.coreLoop_exp, Skein.thinBand_apply, mul_zero]
      exact hb.core _ t))
  rw [← hk]
  rcases he i with h | h
  · exact hhom _ _ h
  · exact (hhom _ _ h).trans (hinv _)

/-- An operator which adds vertical bands on the circles round a hole, above the link, adds the
longitudes of that hole. -/
theorem adds_longitude {Θ : bhmvStateSpace R A genera ≃ₗ[R] StandardStateSpace genera R A}
    (hΘ : ∀ L V (W : Skein.FramedLink (𝓡 3) (standardHandlebodies genera)),
      linkClass L = Quotient.mk
        (Skein.FramedLink.isotopySetoid (𝓡 3) (standardHandlebodyUnion genera)) V →
      Subtype.val '' (W : Set (standardHandlebodies genera)) =
        Subtype.val '' (V : Set (standardHandlebodyUnion genera)) →
      Θ (bhmvStateSpace.vector R A L) = StandardStateSpace.ofLink R A W)
    (q : Hole genera) {T : Module.End R (StandardStateSpace genera R A)}
    (hT : ∀ (L C W : Skein.FramedLink (𝓡 3) (standardHandlebodies genera)) (h w : ℝ),
      0 < w → 2 * (q.1 : ℕ) < h - w → h + w < 2 * (q.1 : ℕ) + 1 →
      Subtype.val '' (C : Set (standardHandlebodies genera)) =
        {p : (EuclideanSpace ℝ (Fin 3)) | p 2 ∈ Set.Icc (h - w) (h + w) ∧
          ‖(⟨p 0, p 1⟩ : ℂ) - 3 * ((q.2 : ℕ) + 1)‖ = 5 / 4} →
      (∀ x ∈ L, (x : (EuclideanSpace ℝ (Fin 3))) 2 ∈ Set.Ioo (2 * (q.1 : ℕ) : ℝ) (2 * (q.1 : ℕ) +
          1) →
        (x : (EuclideanSpace ℝ (Fin 3))) 2 < h - w) →
      (W : Set (standardHandlebodies genera)) =
        (L : Set (standardHandlebodies genera)) ∪ (C : Set (standardHandlebodies genera)) →
      T (StandardStateSpace.ofLink R A L) = StandardStateSpace.ofLink R A W) :
    (longitudeKind q.1 q.2).Adds (Θ.symm.conj T) := by
  rintro K S ⟨h, hh, rfl⟩ hav
  obtain ⟨w, hw, hl, hu, V, C, W, L, hV, hC, hbelow, hW, hL, hWc⟩ :=
    exists_linkClass_eq_longitude_union q K hh hav
  refine ⟨L, hL, ?_⟩
  obtain ⟨V', hV'⟩ := exists_link_standardHandlebodies V
  obtain ⟨C', hC'⟩ := exists_link_standardHandlebodies C
  obtain ⟨W', hW'⟩ := exists_link_standardHandlebodies W
  apply Θ.injective
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, Θ.apply_symm_apply,
    hΘ K V V' hV hV', hΘ L W W' hWc hW']
  refine hT V' C' W' h w hw hl hu ?_ (fun x hx hz => ?_)
    (Subtype.val_injective.image_injective ?_)
  · rw [hC', hC]
    ext p
    have hn : ∀ p : EuclideanSpace ℝ (Fin 3), ‖(⟨p 0, p 1⟩ : ℂ) - 3 * ((q.2 : ℕ) + 1)‖ = 5 / 4 ↔
        (p 0 - holeX q.1 q.2) ^ 2 + p 1 ^ 2 = (5 / 4) ^ 2 := fun p => by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      simp [holeX, sq]
    constructor
    · rintro ⟨x, ⟨hc, hz⟩, rfl⟩
      exact ⟨hz, (hn _).2 hc⟩
    · rintro ⟨hz, hc⟩
      have hc' := (hn p).1 hc
      have hmem : p ∈ standardHandlebodyUnion genera := by
        have hp := (longitudeKind (genera := genera) q.1 q.2).image_subset
          (S := circleShape q.1 q.2 (p 2))
          ⟨p 2, ⟨by linarith [hz.1], by linarith [hz.2]⟩, rfl⟩
        refine hp ⟨p, ⟨(p 0 - holeX q.1 q.2) / (5 / 4), p 1 / (5 / 4), ?_, ?_, ?_, rfl⟩, rfl⟩
        · field_simp; linarith
        all_goals simp [circleShape]; ring
      exact ⟨⟨p, hmem⟩, ⟨hc', hz⟩, rfl⟩
  · obtain ⟨y, hy, hyx⟩ := hV'.subset ⟨x, hx, rfl⟩
    rw [← hyx] at hz ⊢
    exact hbelow y hy ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · rw [image_union, hW', hV', hC', hW, image_union, union_comm]

end Export

end
