import Canon.Lemmas.CobordismProgram.CalabiYau.RoundDiscs.Tilt
import Canon.Lemmas.HigherCat.CoherentExhaust
import Mathlib.Topology.TietzeExtension

/-!
# The round discs model the base

A simplex of round discs has a continuous family of points of `X` that carry its discs.  Discs
without tilt over given points extend from the faces of a simplex: the frames lift, the planes
extend smoothly with two new coordinates to keep them two-dimensional, and the tilts are zero.  So
the map from the round discs to the singular simplices of `X` is a weak equivalence.

## Main definitions

* `CobordismProgram.roundDiscsBase E`: the map sending round discs to the points that carry them.

## Main results

* `CobordismProgram.roundDiscsBase_app`: its values.
* `CobordismProgram.isWeakEquivalence_roundDiscsBase`: it is a weak equivalence.
-/

open CategoryTheory Simplicial Opposite Set Bundle HigherBord HigherCat
open HigherBord.ExtSimplex (map_succAbove_val_self map_succAbove_val_succAbove)
open scoped Matrix ContDiff

noncomputable section

namespace CobordismProgram

namespace RoundDiscs

variable {l N : ℕ}

/-- The product of the squares of the coordinates. -/
def facesWeight (s : ExtSimplex l) : ℝ := ∏ i, s.1 i ^ 2

/-- The weight is smooth. -/
theorem isSmooth_facesWeight : ExtSimplex.IsSmooth (facesWeight (l := l)) :=
  ⟨fun x => ∏ i, x i ^ 2, by fun_prop, fun _ => rfl⟩

/-- The weight vanishes exactly on the faces. -/
theorem facesWeight_eq_zero {s : ExtSimplex l} : facesWeight s = 0 ↔ ∃ j, s.1 j = 0 := by
  simp [facesWeight, Finset.prod_eq_zero_iff]

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- **Discs without tilt extend from the faces**, once their planes are smooth there. -/
theorem exists_flat_extension {k : Fin 2 → ℕ} (hk : ∀ i, 1 ≤ k i) (g : C(ExtSimplex l, X))
    {b : ∀ s, Fin 2 → E (g s)} (hb : ∀ s, Orthonormal ℝ (b s))
    (hbc : ∀ i, Continuous fun s => TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g s) (b s i))
    {W : ExtSimplex l → Fin 2 → Fin N → ℝ} (hW : Continuous W)
    (horth : ∀ j s, s.1 j = 0 → IsOrthPair (W s))
    (hface : ∀ a : ExtSimplex l → Fin 2 → Fin N → ℝ, ExtSimplex.IsSmooth a →
      (∀ j s, s.1 j = 0 → IsStraightenable fun i => planePart (a s i) (W s)) →
      ∀ j, ∃ G : ExtSimplex l → Fin 2 → Fin N → ℝ, ExtSimplex.IsSmooth G ∧
        ∀ s : ExtSimplex l, s.1 j = 0 → G s = straighten fun i => planePart (a s i) (W s)) :
    ∃ p : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 k l,
      IsRoundDiscFamily E p.1.1 (p.1.2 0) ∧
        (∀ s, ∃ v, IsDiscAt (p.1.2 0) s v 0 (g s) (b s)) ∧
        ∀ j s, s.1 j = 0 → IsDiscAt (p.1.2 0) s (fun i => extendZero N (W s i)) 0 (g s) (b s) := by
  obtain ⟨T, a, hTc, hT, ha, hTa⟩ := exists_turn hW (S := {s | ∃ j, s.1 j = 0})
    fun s ⟨j, hj⟩ => horth j s hj
  obtain ⟨F, hF, hFe⟩ := TangleGeneral.exists_isSmooth_eq_on_faces (F := Finset.univ)
    (g := fun s => straighten fun i => planePart (a s i) (W s))
    fun j _ => hface a ha (fun j s hs => (hTa s ⟨j, hs⟩).1) j
  have hF' : ∀ j s, s.1 j = 0 → F s = turn (T s) (W s) := fun j s hs =>
    (hFe j (Finset.mem_univ j) s hs).trans (hTa s ⟨j, hs⟩).2.symm
  let U : ExtSimplex l → Fin 2 → Fin (N + 2) → ℝ :=
    fun s => straighten (raise (F s) (facesWeight s))
  have hstr : ∀ s, IsStraightenable (raise (F s) (facesWeight s)) := fun s => by
    by_cases h : facesWeight s = 0
    · obtain ⟨j, hj⟩ := facesWeight_eq_zero.1 h
      rw [h, hF' j s hj]
      exact ((horth j s hj).turn (hT s)).raise.isStraightenable
    · exact isStraightenable_raise _ h
  have hUs : ExtSimplex.IsSmooth U := isSmooth_comp
    (φ := fun x : (Fin 2 → Fin N → ℝ) × ℝ => straighten (raise x.1 x.2))
    (isSmooth_prod hF isSmooth_facesWeight) fun s =>
      (contDiffAt_straighten (hstr s)).comp (g := straighten)
        (f := fun x : (Fin 2 → Fin N → ℝ) × ℝ => raise x.1 x.2) (F s, facesWeight s)
        contDiff_raise.contDiffAt
  obtain ⟨p, hp, hpd⟩ := exists_disc (fun s => isOrthPair_straighten (hstr s)) hUs
    (D := fun _ => 0) (ExtSimplex.isSmooth_const 0) (fun _ => by simp) hk g
    (fun s => turn (T s) (b s)) (fun s => orthonormal_turn (hb s) (hT s))
    (continuous_turn_frame hbc hTc)
  have h0 : ∀ {T : Fin 2 → Fin 2 → ℝ}, turn T (0 : Fin 2 → ℝ) = 0 := fun {T} => by
    funext i
    simp [turn]
  have hback : ∀ s, IsDiscAt (p.1.2 0) s
      (turn (fun i j => T s j i) fun i => extendZero (N + 2) (U s i)) 0 (g s) (b s) := fun s => by
    have := (hpd s).turn (hT s).transpose
    simpa only [h0, turn_transpose_turn (hT s)] using this
  refine ⟨p, hp, fun s => ⟨_, hback s⟩, fun j s hs => ?_⟩
  have e : (fun i => extendZero (N + 2) (U s i)) =
      turn (T s) fun i => extendZero N (W s i) := by
    have hu : U s = raise (turn (T s) (W s)) 0 := by
      show straighten _ = _
      rw [facesWeight_eq_zero.2 ⟨j, hs⟩, hF' j s hs,
        ((horth j s hs).turn (hT s)).raise.straighten_eq]
    rw [hu, turn_extendZero]
    funext i m
    by_cases hm : m < N
    · simp [extendZero, raise, hm, lt_of_lt_of_le hm (Nat.le_add_right N 2), Fin.append,
        Fin.addCases]
    · by_cases hm' : m < N + 2 <;> simp [extendZero, raise, hm, hm', Fin.append, Fin.addCases]
  have := hback s
  rwa [e, turn_transpose_turn (hT s)] at this

/-- Discs on two faces that agree where these meet. -/
theorem exists_face_data {m : ℕ} {f : (∂Δ[m + 1] : SSet.{0}) ⟶ (flatDiscs E : SSet.{0})}
    {j k : Fin (m + 2)} {z z' : ExtSimplex m} (hjk : j ≠ k)
    (h : ExtSimplex.map j.succAbove z = ExtSimplex.map k.succAbove z')
    {v v' : Fin 2 → ℕ → ℝ} {x : X} {b : Fin 2 → E x}
    (hd : IsDiscAt ((SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)).1.1.1.2 (0 : Fin 1)) z v 0 x b)
    (hd' : IsDiscAt ((SSet.yonedaEquiv (SSet.boundary.ι k ≫ f)).1.1.1.2 (0 : Fin 1)) z' v' 0 x b) :
    v = v' := by
  obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hjk.symm
  have hz : z.1 k' = 0 := by
    rw [← map_succAbove_val_succAbove j z k', h, map_succAbove_val_self]
  obtain _ | m := m
  · have := z.sum_eq_one
    rw [Fin.sum_univ_one, show (0 : Fin 1) = k' from Subsingleton.elim _ _, hz] at this
    exact absurd this zero_ne_one
  obtain ⟨z'', rfl⟩ : ∃ y, ExtSimplex.map k'.succAbove y = z :=
    ⟨_, ExtSimplex.map_faceProj k' z hz⟩
  obtain ⟨q', hq'⟩ := SimplexCategory.eq_comp_δ_of_not_surjective'
    (SimplexCategory.δ k' ≫ SimplexCategory.δ j) (j.succAbove k') fun x e =>
      Fin.succAbove_ne k' x (Fin.succAbove_right_injective e)
  have hh : SSet.stdSimplex.map (SimplexCategory.δ k') ≫ SSet.boundary.ι j ≫ f =
      SSet.stdSimplex.map q' ≫ SSet.boundary.ι (j.succAbove k') ≫ f := by
    have : SSet.stdSimplex.map (SimplexCategory.δ k') ≫ SSet.boundary.ι j =
        SSet.stdSimplex.map q' ≫ SSet.boundary.ι (j.succAbove k') := by
      rw [← cancel_mono (∂Δ[m + 1 + 1] : (Δ[m + 1 + 1] : SSet.{0}).Subcomplex).ι, Category.assoc,
        Category.assoc, SSet.boundary.ι_ι, SSet.boundary.ι_ι]
      show SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ =
        SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _
      exact ((SSet.stdSimplex.map_comp _ _).symm.trans (congrArg SSet.stdSimplex.map hq')).trans
        (SSet.stdSimplex.map_comp _ _)
    rw [← Category.assoc, ← Category.assoc, this]
  have he := congrArg SSet.yonedaEquiv hh
  rw [← SSet.yonedaEquiv_naturality, ← SSet.yonedaEquiv_naturality] at he
  have hz' : z' = ExtSimplex.map q'.toOrderHom z'' := by
    have e : ExtSimplex.map j.succAbove (ExtSimplex.map k'.succAbove z'') =
        ExtSimplex.map (j.succAbove k').succAbove (ExtSimplex.map q'.toOrderHom z'') := by
      rw [← ExtSimplex.map_comp, ← ExtSimplex.map_comp]
      refine congrArg (fun θ => ExtSimplex.map θ z'') (funext fun x => ?_)
      exact DFunLike.congr_fun (congrArg SimplexCategory.Hom.toOrderHom hq') x
    refine ExtSimplex.ext (funext fun i => ?_)
    rw [← map_succAbove_val_succAbove (j.succAbove k') z' i, ← h, e, map_succAbove_val_succAbove]
  subst hz'
  have h1 := (isDiscAt_preimage (SimplexCategory.δ k').toOrderHom).2 hd
  have h2 := (isDiscAt_preimage q'.toOrderHom).2 hd'
  have hG := congrArg (fun q : (flatDiscs E : SSet.{0}).obj (op ⦋m⦌) => q.1.1.1.2 (0 : Fin 1)) he
  exact (((congrArg (fun G => IsDiscAt G z'' v 0 x b) hG).mp h1).unique h2).1

end RoundDiscs

open RoundDiscs

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- The map sending a simplex of round discs to the points of `X` that carry its discs. -/
def roundDiscsBase :
    (roundDiscs E : SSet.{0}) ⟶ ContinuousMap.yonedaPresheaf extSimplexTop X where
  app _ := ↾fun p => (exists_basePoints (p := p.1.1) p.2).choose
  naturality L L' f := by
    ext p
    refine ContinuousMap.ext fun s => ?_
    obtain ⟨v, c, x, b, hd⟩ := p.2.2 (ExtSimplex.map f.unop.toOrderHom s)
    exact ((exists_basePoints ((roundDiscs E).map f p.2)).choose_spec s v c x b
      ((isDiscAt_preimage _).2 hd)).trans
        ((exists_basePoints (p := p.1.1) p.2).choose_spec _ v c x b hd).symm

variable {E}

/-- The point over a parameter is the one of any data of the disc there. -/
theorem roundDiscsBase_app {L : SimplexCategoryᵒᵖ} (p : (roundDiscs E : SSet.{0}).obj L)
    {s : ExtSimplex L.unop.len} {v : Fin 2 → ℕ → ℝ} {c : Fin 2 → ℝ} {x : X} {b : Fin 2 → E x}
    (hd : IsDiscAt (p.1.1.1.2 (0 : Fin 1)) s v c x b) :
    (show C(ExtSimplex L.unop.len, X) from (roundDiscsBase E).app L p) s = x :=
  (exists_basePoints (p := p.1.1) p.2).choose_spec s v c x b hd

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]

/-- Discs without tilt lift against boundaries. -/
theorem hasLiftingProperty_boundary_flatDiscs (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι
      (SSet.Subcomplex.homOfLE (flatDiscs_le E) ≫ roundDiscsBase E) := by
  refine ⟨fun {f β} sq => ?_⟩
  let g : C(ExtSimplex n, X) := SSet.yonedaEquiv β
  obtain ⟨b, hb, hbc⟩ := exists_frames (E := E) g
  have hright : ∀ p : (flatDiscs E : SSet.{0}).obj (op ⦋n⦌),
      (∀ s, ∃ v, IsDiscAt (p.1.1.1.2 (0 : Fin 1)) s v 0 (g s) (b s)) →
      SSet.yonedaEquiv.symm p ≫ SSet.Subcomplex.homOfLE (flatDiscs_le E) ≫ roundDiscsBase E = β :=
    fun p hp => by
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      refine ContinuousMap.ext fun s => ?_
      obtain ⟨v, hd⟩ := hp s
      exact roundDiscsBase_app (E := E) ⟨p.1, p.2.1⟩ hd
  obtain _ | m := n
  · have hno : ∀ j (s : ExtSimplex 0), s.1 j ≠ 0 := fun j s hs => by
      have := s.sum_eq_one
      rw [Fin.sum_univ_one, show (0 : Fin 1) = j from Subsingleton.elim _ _, hs] at this
      exact zero_ne_one this
    obtain ⟨p, hp, hd, -⟩ := exists_flat_extension (E := E)
      (k := fun i => (cellTop.2.unop i).len) one_le_len g hb hbc (N := 0) (W := fun _ => 0)
      continuous_const (fun j s hs => absurd hs (hno j s))
      (fun a _ _ j => ⟨fun _ => 0, ExtSimplex.isSmooth_const 0, fun s hs => absurd hs (hno j s)⟩)
    let q : (flatDiscs E : SSet.{0}).obj (op ⦋0⦌) :=
      ⟨⟨p, isNoncompactTuple_of_isRoundDiscFamily hp⟩, hp,
        fun s => let ⟨v, h⟩ := hd s; ⟨v, _, _, h⟩⟩
    exact CommSq.HasLift.mk'
      { l := SSet.yonedaEquiv.symm q
        fac_left := SSet.boundary.hom_ext₀
        fac_right := hright q hd }
  let F : ∀ j : Fin (m + 2), (flatDiscs E : SSet.{0}).obj (op ⦋m⦌) :=
    fun j => SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)
  let gj : ∀ j : Fin (m + 2), C(ExtSimplex m, X) :=
    fun j => g.comp (extSimplexMap (SimplexCategory.δ j))
  have hFg : ∀ j s v c x (b : Fin 2 → E x),
      IsDiscAt ((F j).1.1.1.2 (0 : Fin 1)) s v c x b → gj j s = x := fun j s v c x b hd => by
    have e : SSet.boundary.ι j ≫ f ≫ SSet.Subcomplex.homOfLE (flatDiscs_le E) ≫ roundDiscsBase E =
        SSet.stdSimplex.δ j ≫ β := by
      rw [sq.w, ← Category.assoc, SSet.boundary.ι_ι]
    have h' := congrArg SSet.yonedaEquiv e
    rw [← Category.assoc, SSet.yonedaEquiv_comp] at h'
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp] at h'
    refine Eq.trans ?_ (roundDiscsBase_app (E := E) ⟨(F j).1, (F j).2.1⟩ hd)
    exact (congrArg (fun φ => (show C(ExtSimplex m, X) from φ) s) h').symm
  choose r hr using fun j => exists_reading (p := (F j).1.1) (F j).2.1
  let N := Finset.univ.sup r
  choose V C hV hVc hCc hd hP hu using fun j => hr j N (Finset.le_sup (Finset.mem_univ j)) (gj j)
    (hFg j) (fun z => b (ExtSimplex.map j.succAbove z)) (fun z => hb _)
    fun i => (hbc i).comp (ExtSimplex.continuous_map _)
  have hC : ∀ j z, C j z = 0 := fun j z => by
    obtain ⟨v, x, b', h0⟩ := (F j).2.2 z
    obtain rfl : x = g (ExtSimplex.map j.succAbove z) := (hFg j z v 0 x b' h0).symm
    obtain ⟨T, -, -, hT⟩ := h0.exists_change (hd j z).2.2.1
    rw [((hd j z).unique hT).2]
    funext i
    simp [turn]
  simp only [hC] at hd
  let face : ExtSimplex (m + 1) → Fin (m + 2) → ExtSimplex m := fun s j =>
    ExtSimplex.faceProj j s
  have hface : ∀ s j, s.1 j = 0 → ExtSimplex.map j.succAbove (face s j) = s := fun s j h =>
    ExtSimplex.map_faceProj j s h
  let W₀ : ExtSimplex (m + 1) → Fin 2 → Fin N → ℝ := fun s =>
    if h : ∃ j, s.1 j = 0 then V h.choose (face s h.choose) else 0
  have hW₀ : ∀ j z, W₀ (ExtSimplex.map j.succAbove z) = V j z := fun j z => by
    have hex : ∃ i, (ExtSimplex.map j.succAbove z).1 i = 0 :=
      ⟨j, map_succAbove_val_self j z⟩
    simp only [W₀, dif_pos hex]
    have hs := hface _ _ hex.choose_spec
    generalize hex.choose = i at hs ⊢
    generalize face _ i = z' at hs ⊢
    by_cases hij : i = j
    · subst hij
      exact congrArg (V i) (ExtSimplex.ext (funext fun q => by
        rw [← map_succAbove_val_succAbove i z' q, hs, map_succAbove_val_succAbove]))
    · have h1 := hd i z'
      have h2 := hd j z
      have hgen : ∀ s, ExtSimplex.map i.succAbove z' = s →
          IsDiscAt ((F i).1.1.1.2 (0 : Fin 1)) z' (fun q => extendZero N (V i z' q)) 0 (g s)
            (b s) :=
        fun s hs => hs ▸ h1
      have := exists_face_data hij hs (hgen _ hs) h2
      exact funext fun q => extendZero_injective N (congrFun this q)
  have hWc : ContinuousOn W₀ (⋃ j : Fin (m + 2), {s | s.1 j = 0}) := by
    refine (locallyFinite_of_finite _).continuousOn_iUnion
      (fun j => isClosed_eq ((continuous_apply j).comp continuous_subtype_val) continuous_const)
      fun j => ?_
    refine ContinuousOn.congr (f := fun s => V j (face s j)) ?_ fun s hs => by
      conv_lhs => rw [← hface s j hs]
      exact hW₀ j _
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hVc j).comp
      (?_ : Continuous fun s : {s : ExtSimplex (m + 1) | s.1 j = 0} => face s.1 j)
    refine continuous_induced_rng.2 (continuous_pi fun q => ?_)
    refine (((continuous_apply (j.succAbove q)).comp continuous_subtype_val).comp
      continuous_subtype_val).congr fun s => ?_
    show (s.1 : ExtSimplex (m + 1)).1 (j.succAbove q) = (face s.1 j).1 q
    conv_lhs => rw [← hface s.1 j s.2]
    exact map_succAbove_val_succAbove _ _ _
  obtain ⟨W, hWe⟩ := ContinuousMap.exists_restrict_eq
    (isClosed_iUnion_of_finite fun j : Fin (m + 2) =>
      isClosed_eq ((continuous_apply j).comp continuous_subtype_val) continuous_const)
    ⟨_, continuousOn_iff_continuous_domRestrict.1 hWc⟩
  have hWV : ∀ j z, W (ExtSimplex.map j.succAbove z) = V j z := fun j z =>
    (DFunLike.congr_fun hWe ⟨_, mem_iUnion.2 ⟨j, map_succAbove_val_self j z⟩⟩).trans (hW₀ j z)
  obtain ⟨p, hp, hpd, hpf⟩ := exists_flat_extension (E := E)
    (k := fun i => (cellTop.2.unop i).len) one_le_len g hb hbc W.continuous
    (fun j s hs => by
      rw [← hface s j hs, hWV]
      exact hV j _)
    (fun a ha hst j => exists_isSmooth_eq_on_face j (by
      refine isSmooth_comp ?_ fun z => contDiffAt_straighten (hst j _ (map_succAbove_val_self j z))
      have ha' := ha.comp_map j.succAbove
      refine isSmooth_of_contDiff_coordInv (contDiff_pi.2 fun i => ?_)
      simp only [hWV]
      obtain ⟨A, hA, hAa⟩ := ha'
      exact contDiff_coordInv (hP j (fun z => a (ExtSimplex.map j.succAbove z) i)
        ⟨fun x => A x i, (contDiff_apply ℝ _ i).comp hA, fun z => congrFun (hAa z) i⟩)))
  let q : (flatDiscs E : SSet.{0}).obj (op ⦋m + 1⦌) :=
    ⟨⟨p, isNoncompactTuple_of_isRoundDiscFamily hp⟩, hp,
      fun s => let ⟨v, h⟩ := hpd s; ⟨v, _, _, h⟩⟩
  refine CommSq.HasLift.mk'
    { l := SSet.yonedaEquiv.symm q, fac_left := ?_, fac_right := hright q hpd }
  refine SSet.boundary.hom_ext fun j => SSet.yonedaEquiv.injective ?_
  rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp,
    Equiv.apply_symm_apply]
  refine Subtype.ext (Subtype.ext (eq_of_isDiscAt
    ((flatDiscs E).map (SimplexCategory.δ j).op q.2).1 (F j).2.1 fun z => ?_))
  refine ⟨_, _, _, _, (isDiscAt_preimage _).2 (hpf j _ (map_succAbove_val_self j z)), ?_⟩
  exact (congrArg (fun w => IsDiscAt _ z (fun i => extendZero N (w i)) 0 _ _) (hWV j z)).mpr
    (hd j z)

/-- **The round discs model the base**: sending round discs to the points that carry them is a
weak equivalence with the singular simplices of `X`. -/
theorem isWeakEquivalence_roundDiscsBase :
    HigherCat.IsWeakEquivalence (roundDiscsBase E) := by
  refine isWeakEquivalence_flatDiscs_le.of_comp_left (isWeakEquivalence_of_rlp_monomorphisms ?_)
  rw [SSet.rlp_monomorphisms]
  intro A B i hi
  obtain ⟨n⟩ := hi
  exact hasLiftingProperty_boundary_flatDiscs n

end CobordismProgram

end
