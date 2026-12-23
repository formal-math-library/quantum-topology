/-
The transform of the sheaf of a cup moves sheaves at most one degree up or down.
-/
import Canon.Lemmas.Algebra.Homology.ResolutionTensor.TwoTerm
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Amplitude.Cap
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapPiece
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CompositeTor
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.BubblePushforward

/-!
# The transform of the sheaf of a cup moves sheaves at most one degree up or down

The correspondence of a cup is a divisor in the longer chains with a piece of it inverted, and a
projective line bundle over the shorter ones.  So pullback from the longer chains followed by the
tensor product with the sheaf of the cup has cohomology in degrees `-1` and `0` alone, in degree
`0` alone for flat sheaves, and pushforward raises these degrees by at most one.

## Main results

* `CautisKamnitzer.IsAwayPiece.exactAt_tensorRight`
* `CautisKamnitzer.isTwoCover_cupLongIdeal`
* `CautisKamnitzer.isZero_homology_fourierMukai_cupSheaf`
* `CautisKamnitzer.isZero_homology_fourierMukai_cupSheaf_of_flat`
-/

noncomputable section

open CategoryTheory CategoryTheory.Linear Limits AlgebraicGeometry GradedRingDiagram

open scoped TensorProduct

namespace CautisKamnitzer

open Chain

/-- A piece of the zeros of a regular element has no Tor below degree minus one. -/
theorem IsAwayPiece.exactAt_tensorRight {P B : Type} [CommRing P] [CommRing B] {q : P →+* B}
    {e h : P} {J : Ideal B} (hp : IsAwayPiece q (Ideal.span {e}) h J) (he : IsSMulRegular P e)
    {L : ModuleCat.{0} B} (E : L ≃ₗ[B] B ⧸ J) {G : CochainComplex (ModuleCat.{0} P) ℤ}
    [G.IsStrictlyLE 0] (hG : ∀ p, Module.Flat P (G.X p))
    (ρ : G ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
      ((ModuleCat.restrictScalars q).obj L)) [QuasiIso ρ] (M : ModuleCat.{0} P) {n : ℤ}
    (hn : n < -1) :
    (((MonoidalCategory.tensorRight M).mapHomologicalComplex _).obj G).ExactAt n := by
  obtain ⟨j, hjs, hj, hjk⟩ := hp.exists_localization_quotient
  let T := Localization.Away h
  have hT : IsSMulRegular T e := (TensorProduct.rid P T).isSMulRegular_congr e |>.1 (he.lTensor T)
  let g : ModuleCat.of P T ⟶ (ModuleCat.restrictScalars q).obj L := ModuleCat.ofHom
    (Y := ((ModuleCat.restrictScalars q).obj L : ModuleCat P))
    { toFun := fun t => E.symm (j t)
      map_add' := fun t t' => by rw [map_add, map_add]; rfl
      map_smul' := fun p t => by
        rw [Algebra.smul_def, map_mul, hj]
        exact (congrArg E.symm (Algebra.smul_def (q p) (j t)).symm).trans
          (E.symm.map_smul (q p) (j t)) }
  let f : ModuleCat.of P T ⟶ ModuleCat.of P T := ModuleCat.ofHom (e • LinearMap.id)
  have hfg (t : T) : E.symm (j (e • t)) = 0 := by rw [(hjk _).2 ⟨t, rfl⟩, map_zero]
  let S := ShortComplex.mk f g (ModuleCat.hom_ext (LinearMap.ext fun t => hfg t))
  have : Mono S.f := (ModuleCat.mono_iff_injective f).2 hT
  have : Epi S.g := (ModuleCat.epi_iff_surjective g).2 fun y => by
    obtain ⟨t, ht⟩ := hjs (E y)
    exact ⟨t, (congrArg E.symm ht).trans (E.symm_apply_apply y)⟩
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (S.moduleCat_exact_iff.2 fun t ht =>
    (hjk t).1 (E.symm.injective (ht.trans (map_zero E.symm).symm))) inferInstance inferInstance
  have : Module.Flat P S.X₁ := inferInstanceAs (Module.Flat P T)
  have : Module.Flat P S.X₂ := inferInstanceAs (Module.Flat P T)
  exact CochainComplex.exactAt_tensorRight_of_lt_neg_one hS hG ρ M hn

variable {N a : ℕ} (ha : a ≤ N) (ha₂ : a + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (i : Fin (a + 1))

/-- The relation of the correspondence of a cup, the longer chain first. -/
abbrev cupLongRel : ChainRelation N (a + 2) N a := fun _ _ L M => InCapCorrespondence i M L

/-- The ideal of the correspondence of a cup on a product of intersections of charts. -/
abbrev cupLongIdeal (U : ChartSet (a + 2) × ChartSet a) :
    Ideal (((chartDiagram ha₂ d w).prod (chartDiagram ha d w)).ring U) :=
  locusIdeal ha₂ ha (cupLongRel i) U

include ha₂ in
/-- The correspondence of a cup is cut out by an ideal. -/
theorem exists_ideal_cupLongRel (A : Type) [CommRing A] (L : Chain A N (a + 2))
    (K : Chain A N a) (t : Frame N (a + 2)) (s : Frame N a) (hL : L.IsFramedBy t)
    (hK : K.IsFramedBy s) : ∃ I : Ideal A, ∀ (B : Type) [CommRing B] (φ : A →+* B),
      (∀ x ∈ I, φ x = 0) ↔ cupLongRel i B (L.map φ) (K.map φ) :=
  (fun _ _ => exists_ideal_capRel i ha₂ hK hL) t s

/-- The sheaf of a cup is on each open the functions on the correspondence. -/
theorem nonempty_tot_cupSheaf_equiv (U : ChartSet (a + 2) × ChartSet a) :
    Nonempty (Tot (cupSheaf ha d w ha₂ i) U ≃ₗ[((chartDiagram ha₂ d w).prod
      (chartDiagram ha d w)).ring U] ((chartDiagram ha₂ d w).prod (chartDiagram ha d w)).ring U ⧸
        cupLongIdeal ha ha₂ d w i U) := by
  obtain ⟨c, e, c', e', η, η', h⟩ := exists_isCrossingBasis ha₂ d w i (U.1, U.1)
  have hc : HasComponents (X := (chartDiagram ha₂ d w).prod (chartDiagram ha d w))
      (locusIdeal ha₂ ha (cupLongRel i) U) := fun x hx k =>
    component_mem_locusIdeal d w (fun A B _ _ f L K h => h.map ha₂ f)
      (fun A _ u c hu L M h => ⟨fun k hk => by rw [member_scale, member_scale, h.1 k hk],
        fun k hk hk' => by
          rw [member_scale, member_scale, h.2 k hk hk', map_scaleEquiv_comap_shift hu]⟩) hx k
  exact ⟨((h.isTrivialisedBy_dual.pullback (Map.fst (chartDiagram ha₂ d w)
    (chartDiagram ha d w)) (V := U)).isCyclicBy_restrictTo
      (locusIdeal ha₂ ha (cupLongRel i))
      (fun h x hx => res_mem_locusIdeal ha₂ ha _ h x hx) hc).totEquiv⟩

variable [LinearOrder (Fin (a + 2) → Fin 2)]

/-- **The two charts of words with a pair inserted cover the correspondence of a cup over an
intersection of charts of the shorter chains.** -/
theorem isTwoCover_cupLongIdeal (V : ChartSet a) {f : Fin 2 → Fin (a + 2) → Fin 2}
    (hf : IsBubbleWords i (V, V) f) :
    IsTwoCover (X := chartDiagram ha₂ d w) (Y := chartDiagram ha d w) f V
      (cupLongIdeal ha ha₂ d w i) := by
  obtain ⟨u, hu, v, hv, hfv⟩ := hf
  refine isTwoCover_of_capRel ha₂ d w (Nat.le_of_lt_succ i.2) _ _ V hv hfv
    fun U₀ F _ _ φ hφ => ?_
  exact ⟨_, ((isUniversalFor_chartChain ha V).1 _
    (Finset.mem_image_of_mem (wordFrame ha) hu)).map _,
    (forall_mem_locusIdeal_iff (exists_ideal_cupLongRel ha₂ i) (U₀, V) φ).1 hφ⟩

omit [LinearOrder (Fin (a + 2) → Fin 2)] in
/-- The ideal of the correspondence kills the sheaf of a cup. -/
theorem smul_tot_cupSheaf_eq_zero (U : ChartSet (a + 2) × ChartSet a) :
    ∀ b ∈ cupLongIdeal ha ha₂ d w i U, ∀ x : Tot (cupSheaf ha d w ha₂ i) U, b • x = 0 := by
  intro b hb x
  obtain ⟨e⟩ := nonempty_tot_cupSheaf_equiv ha ha₂ d w i U
  refine e.injective ?_
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (e x)
  rw [map_smul, map_zero, ← hc]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right c _ hb)

/-- Over every intersection of charts of the shorter chains two charts cover the correspondence. -/
theorem exists_isTwoCover_cupLongIdeal (V : ChartSet a) :
    ∃ f : Fin 2 → Fin (a + 2) → Fin 2, IsTwoCover (X := chartDiagram ha₂ d w)
      (Y := chartDiagram ha d w) f V (cupLongIdeal ha ha₂ d w i) :=
  (exists_isBubbleWords (i : ℕ) (V, V)).imp fun _ hf =>
    isTwoCover_cupLongIdeal ha ha₂ d w i V hf

/-- **The transform by the sheaf of a cup moves a sheaf at most one degree up or down.** -/
theorem isZero_homology_fourierMukai_cupSheaf (M : (chartDiagram ha₂ d w).Modules)
    (hM : IsCoherent M) {n j : ℤ} (hj : j < n - 1 ∨ n + 1 < j) :
    IsZero ((DerivedCategory.homologyFunctor (chartDiagram ha d w).Modules j).obj
      (((fourierMukai (chartDiagram ha₂ d w) (chartDiagram ha d w)).obj
        (shiftedSheaf (cupSheaf ha d w ha₂ i) 0 0)).obj
          ((DerivedCategory.singleFunctor (chartDiagram ha₂ d w).Modules n).obj M))) := by
  refine isZero_homology_fourierMukai_shiftedSheaf _ _ ?_
  refine isZero_homology_fourierMukai_of_two (a := -1)
    (isPolynomialLocalization_chartDiagram ha₂ d w) (isPolynomialLocalization_chartDiagram ha d w)
    hM (isCoherent_cupSheaf ha d w ha₂ i) (fun p hp U G hle hG ρ hρ => ?_)
    (smul_tot_cupSheaf_eq_zero ha ha₂ d w i) (exists_isTwoCover_cupLongIdeal ha ha₂ d w i)
    (by omega)
  obtain ⟨u, hu⟩ := U.1.2
  have hw : wordFrame ha₂ u ∈ chartFrames ha₂ U.1 := Finset.mem_image_of_mem _ hu
  have hV := isUniversalFor_chartChain ha₂ U.1
  obtain ⟨e, he⟩ := exists_capDivisor ha₂ (show (i : ℕ) + 2 ≤ a + 2 by omega) hV hw
  obtain ⟨h, hpiece⟩ := exists_isAwayPiece_capRel (Nat.le_of_lt_succ i.2) ha₂
    (isUniversalFor_chartChain ha U.2) hV hw he fun A _ _ φ =>
      forall_mem_locusIdeal_iff (exists_ideal_cupLongRel ha₂ i) U φ
  obtain ⟨E⟩ := nonempty_tot_cupSheaf_equiv ha ha₂ d w i U
  have hreg : IsSMulRegular (chartOverlap ha₂ U.1) e := fun x y hxy =>
    sub_eq_zero.1 (capDivisor_eq_zero ha₂ hV hw (by omega) he
      ((mul_sub e x y).trans (sub_eq_zero.2 hxy)))
  exact @IsAwayPiece.exactAt_tensorRight ((chartDiagram ha₂ d w).ring U.1) _ _ _
    ((Map.fst (chartDiagram ha₂ d w) (chartDiagram ha d w)).app U).toRingHom e h _ hpiece hreg
    ((totFunctor U).obj (cupSheaf ha d w ha₂ i)) E G hle hG ρ hρ _ p hp

/-- **The transform by the sheaf of a cup moves a flat sheaf at most one degree up.** -/
theorem isZero_homology_fourierMukai_cupSheaf_of_flat (M : (chartDiagram ha₂ d w).Modules)
    (hM : IsCoherent M)
    (hflat : ∀ U, Module.Flat ((chartDiagram ha₂ d w).ring U) ((totFunctor U).obj M))
    {n j : ℤ} (hj : j < n ∨ n + 1 < j) :
    IsZero ((DerivedCategory.homologyFunctor (chartDiagram ha d w).Modules j).obj
      (((fourierMukai (chartDiagram ha₂ d w) (chartDiagram ha d w)).obj
        (shiftedSheaf (cupSheaf ha d w ha₂ i) 0 0)).obj
          ((DerivedCategory.singleFunctor (chartDiagram ha₂ d w).Modules n).obj M))) :=
  isZero_homology_fourierMukai_shiftedSheaf _ _ <| isZero_homology_fourierMukai_of_two (a := 0)
    (isPolynomialLocalization_chartDiagram ha₂ d w) (isPolynomialLocalization_chartDiagram ha d w)
    hM (isCoherent_cupSheaf ha d w ha₂ i)
    (fun _ hp U _ _ _ ρ _ =>
      haveI := hflat U.1
      CochainComplex.exactAt_tensorRight_of_flat_coefficient ρ _ hp.ne)
    (smul_tot_cupSheaf_eq_zero ha ha₂ d w i) (exists_isTwoCover_cupLongIdeal ha ha₂ d w i)
    (by omega)

end CautisKamnitzer

end
