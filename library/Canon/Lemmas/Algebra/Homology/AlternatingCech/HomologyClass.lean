import Canon.Lemmas.Algebra.Homology.AlternatingCech.Derived
import Canon.Lemmas.Algebra.Homology.TruncationDevissage
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.FinsetComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic

/-!
# The cohomology of a Čech complex of a complex of diagrams

Let `Φ` be a functor to diagrams indexed by finite subsets with exact values, and let `P` be a
property of objects closed under isomorphisms and extensions in exact sequences.  If a complex
has bounded cohomology and for each cohomology object the ordered complex of its diagram has
cohomology with `P`, then so does the Čech complex of the complex: this is the spectral sequence
of the filtration by truncations, used one step at a time.

## Main results

* `CategoryTheory.AlternatingCech.totalOn_single_iso`: the Čech complex of an object in one
  degree is its ordered complex, placed there.
* `CategoryTheory.AlternatingCech.shortExact_map_totalOn`: exactness.
* `CategoryTheory.AlternatingCech.prop_homology_totalOn`: the criterion.
-/

universe v v' u u'

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.AlternatingCech

variable {ι : Type} [LinearOrder ι] {E : Type u'} [Category.{v'} E] [Abelian E]
  {A : Type u} [Category.{v} A] [Abelian A]
  (Φ : E ⥤ Finset ι ⥤ A) [Φ.Additive] {U : Finset (Finset ι)} (hU : IsUpperFamily U)

/-- The values at one subset of a functor to diagrams. -/
abbrev valueAt (s : Finset ι) : E ⥤ A := Φ ⋙ (evaluation (Finset ι) A).obj s

variable [∀ s, PreservesFiniteLimits (Φ ⋙ (evaluation (Finset ι) A).obj s)]
  [∀ s, PreservesFiniteColimits (Φ ⋙ (evaluation (Finset ι) A).obj s)]

/-- Finite products are exact. -/
theorem hasExactLimitsOfShape_discrete (J : Type) [Finite J] :
    HasExactLimitsOfShape (Discrete J) A :=
  have : HasFiniteBiproducts A := HasFiniteBiproducts.of_hasFiniteProducts
  ⟨preservesFiniteColimits_of_natIso (HasBiproductsOfShape.colimIsoLim (C := A) (J := J))⟩

/-- An isomorphism of systems gives one of ordered complexes. -/
theorem isIso_finsetComplexMap [Fintype ι] {G G' : Finset ι ⥤ A} (α : G ⟶ G') [IsIso α] :
    IsIso (FinsetComplex.map α) :=
  have (n : ℕ) : IsIso ((FinsetComplex.map α).f n) :=
    inferInstanceAs (IsIso (Limits.Pi.map fun s : FinsetComplex.Simplex ι n ↦ α.app s.1))
  HomologicalComplex.Hom.isIso_of_components _

omit [∀ s, PreservesFiniteLimits (Φ ⋙ (evaluation (Finset ι) A).obj s)]
  [∀ s, PreservesFiniteColimits (Φ ⋙ (evaluation (Finset ι) A).obj s)] in
/-- The total complexes of a short exact sequence form a short exact sequence, if the values at
the subsets of the family are exact. -/
theorem shortExact_map_totalOn_of_preservesHomology
    (hΦ : ∀ s ∈ U, (valueAt Φ s).PreservesHomology) {S : ShortComplex (CochainComplex E ℤ)}
    (hS : S.ShortExact) : (S.map (totalOn Φ hU)).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  have (u : U) : (valueAt Φ u.1).PreservesHomology := hΦ u.1 u.2
  let val (u : U) : ShortComplex A :=
    (S.map (HomologicalComplex.eval E _ (n + 1 - (u.1.card : ℤ)))).map (valueAt Φ u.1)
  have hval (u : U) : (val u).ShortExact :=
    have := (valueAt Φ u.1).preservesFiniteLimits_of_preservesHomology
    have := (valueAt Φ u.1).preservesFiniteColimits_of_preservesHomology
    (hS.map_of_exact (HomologicalComplex.eval E _ _)).map_of_exact (valueAt Φ u.1)
  let T : ShortComplex (Discrete U ⥤ A) :=
    ShortComplex.mk (X₁ := Discrete.functor fun u ↦ (val u).X₁)
      (X₂ := Discrete.functor fun u ↦ (val u).X₂) (X₃ := Discrete.functor fun u ↦ (val u).X₃)
      (Discrete.natTrans fun u ↦ (val u.as).f) (Discrete.natTrans fun u ↦ (val u.as).g)
      (NatTrans.ext (funext fun u ↦ (val u.as).zero))
  have hmono : Mono T.f :=
    have (u : Discrete U) : Mono (T.f.app u) := (hval u.as).mono_f
    NatTrans.mono_of_mono_app _
  have hepi : Epi T.g :=
    have (u : Discrete U) : Epi (T.g.app u) := (hval u.as).epi_g
    NatTrans.epi_of_epi_app _
  have hexact : T.Exact := by
    rw [ShortComplex.exact_iff_isZero_homology]
    refine Functor.isZero _ fun u ↦ ?_
    exact ((ShortComplex.exact_iff_isZero_homology _).1 (hval u.as).exact).of_iso
      (ShortComplex.mapHomologyIso T ((evaluation (Discrete U) A).obj u)).symm
  have := hasExactLimitsOfShape_discrete (A := A) U
  exact (ShortComplex.ShortExact.mk' hexact hmono hepi).map_of_exact lim

omit [∀ s, PreservesFiniteLimits (Φ ⋙ (evaluation (Finset ι) A).obj s)]
  [∀ s, PreservesFiniteColimits (Φ ⋙ (evaluation (Finset ι) A).obj s)] in
/-- The total complexes preserve quasi-isomorphisms, if the values at the subsets of the family
are exact. -/
theorem quasiIso_totalOn_map_of_preservesHomology
    (hΦ : ∀ s ∈ U, (valueAt Φ s).PreservesHomology) {K L : CochainComplex E ℤ} (f : K ⟶ L)
    [QuasiIso f] : QuasiIso ((totalOn Φ hU).map f) :=
  quasiIso_mapTotal hU ((system Φ).map f) fun s hs ↦
    have := hΦ s hs
    inferInstanceAs (QuasiIso
      (((valueAt Φ s).mapHomologicalComplex (ComplexShape.up ℤ)).map f))

/-- **Exactness.** The total complexes of a short exact sequence form a short exact sequence. -/
theorem shortExact_map_totalOn {S : ShortComplex (CochainComplex E ℤ)} (hS : S.ShortExact) :
    (S.map (totalOn Φ hU)).ShortExact :=
  shortExact_map_totalOn_of_preservesHomology Φ hU (fun _ _ ↦ inferInstance) hS

section Single

variable [Fintype ι]

omit [∀ s, PreservesFiniteLimits (Φ ⋙ (evaluation (Finset ι) A).obj s)]
  [∀ s, PreservesFiniteColimits (Φ ⋙ (evaluation (Finset ι) A).obj s)] in
/-- Below the degree of the object the Čech complex vanishes. -/
theorem isZero_totalOn_single (H : E) {p n : ℤ} (hn : n < p) :
    IsZero (((totalOn Φ (isUpperFamily_nonemptyFamily ι)).obj
      ((HomologicalComplex.single E (ComplexShape.up ℤ) p).obj H)).X n) := by
  refine (IsZero.iff_id_eq_zero _).2 (hom_ext fun s hs q hq ↦ ?_)
  have hqp : q ≠ p := by
    have := Finset.card_pos.2 (mem_nonemptyFamily.1 hs)
    omega
  exact ((valueAt Φ s).map_isZero
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) p H q hqp)).eq_of_tgt _ _

/-- The component in degree `p + q` of the comparison of the Čech complex of an object in degree
`p` with the ordered complex. -/
def singleComparison (H : E) (p : ℤ) (q : ℕ) :
    obj ((system Φ).obj ((HomologicalComplex.single E (ComplexShape.up ℤ) p).obj H))
        (nonemptyFamily ι) (p + q) ⟶ FinsetComplex.obj (Φ.obj H) q :=
  Pi.lift fun s ↦ proj _ _ (p + q) s.1 p ≫
    (Φ.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) p H).hom).app s.1

omit [∀ s, PreservesFiniteLimits (Φ ⋙ (evaluation (Finset ι) A).obj s)]
  [∀ s, PreservesFiniteColimits (Φ ⋙ (evaluation (Finset ι) A).obj s)] in
theorem singleComparison_proj (H : E) (p : ℤ) (q : ℕ) {s : Finset ι} (hs : s.card = q + 1) :
    singleComparison Φ H p q ≫ FinsetComplex.proj (Φ.obj H) q s =
      proj _ _ (p + q) s p ≫
        (Φ.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) p H).hom).app s := by
  simp [singleComparison, FinsetComplex.proj, hs]

omit [∀ s, PreservesFiniteLimits (Φ ⋙ (evaluation (Finset ι) A).obj s)]
  [∀ s, PreservesFiniteColimits (Φ ⋙ (evaluation (Finset ι) A).obj s)] in
theorem isIso_singleComparison (H : E) (p : ℤ) (q : ℕ) :
    IsIso (singleComparison Φ H p q) := by
  let G := (system Φ).obj ((HomologicalComplex.single E (ComplexShape.up ℤ) p).obj H)
  let inv (s : Finset ι) (r : ℤ) : FinsetComplex.obj (Φ.obj H) q ⟶ (G.obj s).X r :=
    if h : r = p then FinsetComplex.proj (Φ.obj H) q s ≫
      (Φ.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) p H).inv).app s ≫
        ((G.obj s).XIsoOfEq h.symm).hom
    else 0
  refine ⟨liftHom (U := nonemptyFamily ι) (p + q) inv, hom_ext fun s hs r hr ↦ ?_,
    FinsetComplex.hom_ext _ fun s hs ↦ ?_⟩
  · rw [Category.assoc, liftHom_proj inv hs hr, Category.id_comp]
    by_cases h : r = p
    · subst h
      have hcard : s.card = q + 1 := by omega
      simp only [inv, dif_pos, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom]
      rw [← Category.assoc, singleComparison_proj Φ H _ q hcard]
      refine (Category.assoc _ _ _).trans ((congrArg
        (proj G (nonemptyFamily ι) (r + (q : ℤ)) s r ≫ ·) ?_).trans (Category.comp_id _))
      refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_
      exact ((valueAt Φ s).mapIso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) r H)
        ).hom_inv_id
    · exact ((valueAt Φ s).map_isZero
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) p H r h)).eq_of_tgt _ _
  · have hmem : s ∈ nonemptyFamily ι :=
      mem_nonemptyFamily.2 (Finset.card_pos.1 (by omega))
    rw [Category.assoc, singleComparison_proj Φ H p q hs, Category.id_comp]
    refine (Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ (Φ.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) p H).hom).app s)
      (liftHom_proj inv hmem (by omega))).trans ?_)
    simp only [inv, dif_pos, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom]
    refine (Category.assoc _ _ _).trans ((congrArg
      (FinsetComplex.proj (Φ.obj H) q s ≫ ·) ?_).trans (Category.comp_id _))
    refine (congrArg (· ≫ _) (Category.comp_id _)).trans ?_
    exact ((valueAt Φ s).mapIso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) p H)
      ).inv_hom_id

omit [∀ s, PreservesFiniteLimits (Φ ⋙ (evaluation (Finset ι) A).obj s)]
  [∀ s, PreservesFiniteColimits (Φ ⋙ (evaluation (Finset ι) A).obj s)] in
theorem singleComparison_comm (H : E) (p : ℤ) (q : ℕ) :
    singleComparison Φ H p q ≫ FinsetComplex.d (Φ.obj H) q =
      ((totalOn Φ (isUpperFamily_nonemptyFamily ι)).obj
          ((HomologicalComplex.single E (ComplexShape.up ℤ) p).obj H)).d (p + q) (p + (q + 1 : ℕ))
        ≫ singleComparison Φ H p (q + 1) := by
  refine FinsetComplex.hom_ext _ fun t ht ↦ ?_
  rw [Category.assoc, FinsetComplex.d_proj _ q (by omega), Preadditive.comp_sum]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (singleComparison_proj Φ H p (q + 1) ht).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  change _ = (d _ (nonemptyFamily ι) (p + q) (p + (q + 1 : ℕ)) ≫ proj _ _ _ t p) ≫ _
  rw [show (p + ((q + 1 : ℕ) : ℤ)) = p + q + 1 by omega,
    d_proj (isUpperFamily_nonemptyFamily ι), dComp]
  rw [show ((((system Φ).obj ((HomologicalComplex.single E (ComplexShape.up ℤ) p).obj H)).obj t).d
      (p - 1) p) = 0 from
    ((valueAt Φ t).map_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) p H
      (p - 1) (by omega))).eq_of_src _ _]
  rw [comp_zero, smul_zero, add_zero]
  refine Eq.trans ?_ (Preadditive.sum_comp _ _ _).symm
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Preadditive.comp_zsmul]
  refine Eq.trans ?_ (Preadditive.zsmul_comp _ _ _).symm
  refine congrArg (_ • ·) ?_
  rw [← Category.assoc,
    singleComparison_proj Φ H p q (by rw [Finset.card_erase_of_mem hi, ht]; omega)]
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) ((Φ.map _).naturality _).symm

omit [∀ s, PreservesFiniteLimits (Φ ⋙ (evaluation (Finset ι) A).obj s)]
  [∀ s, PreservesFiniteColimits (Φ ⋙ (evaluation (Finset ι) A).obj s)] in
/-- The Čech complex of an object in degree `p` is its ordered complex, placed from `p` on. -/
theorem totalOn_single_iso (H : E) (p : ℤ) :
    Nonempty ((totalOn Φ (isUpperFamily_nonemptyFamily ι)).obj
        ((HomologicalComplex.single E (ComplexShape.up ℤ) p).obj H) ≅
      (FinsetComplex.complex (Φ.obj H)).extend (ComplexShape.embeddingUpIntGE p)) := by
  let K := (totalOn Φ (isUpperFamily_nonemptyFamily ι)).obj
    ((HomologicalComplex.single E (ComplexShape.up ℤ) p).obj H)
  let e := ComplexShape.embeddingUpIntGE p
  let φ : K.restriction e ⟶ FinsetComplex.complex (Φ.obj H) :=
    { f := fun q ↦ singleComparison Φ H p q
      comm' := fun i j hij ↦ by
        obtain rfl : i + 1 = j := hij
        rw [FinsetComplex.complex_d]
        exact singleComparison_comm Φ H p i }
  have hφ : e.HasLift φ := fun j _ i' hi' ↦
    (show K.d i' (e.f j) = 0 from (isZero_totalOn_single Φ H (by
      obtain rfl : j = 0 := by
        rwa [ComplexShape.boundaryGE_embeddingUpIntGE_iff] at *
      simp [e] at hi'
      omega)).eq_of_src _ _) ▸ zero_comp
  have hiso (i' : ℤ) : IsIso ((e.liftExtend φ hφ).f i') := by
    by_cases hi : ∃ i, e.f i = i'
    · obtain ⟨i, hi⟩ := hi
      rw [e.isIso_liftExtend_f_iff φ hφ hi]
      exact isIso_singleComparison Φ H p i
    · simp only [not_exists] at hi
      have hlt : i' < p := by
        by_contra h
        exact hi (i' - p).toNat (by simp [e]; omega)
      exact ⟨0, (isZero_totalOn_single Φ H hlt).eq_of_src _ _,
        (HomologicalComplex.isZero_extend_X _ e i' hi).eq_of_src _ _⟩
  have := HomologicalComplex.Hom.isIso_of_components (e.liftExtend φ hφ)
  exact ⟨asIso (e.liftExtend φ hφ)⟩

omit [∀ s, PreservesFiniteLimits (Φ ⋙ (evaluation (Finset ι) A).obj s)]
  [∀ s, PreservesFiniteColimits (Φ ⋙ (evaluation (Finset ι) A).obj s)] in
/-- From the degree of the object on, the Čech complex has the homology of the ordered complex. -/
theorem homology_totalOn_single_iso {H H' : E} (e : H ≅ H') {p n : ℤ} (hn : p ≤ n) :
    Nonempty (((totalOn Φ (isUpperFamily_nonemptyFamily ι)).obj
        ((HomologicalComplex.single E (ComplexShape.up ℤ) p).obj H)).homology n ≅
      (FinsetComplex.complex (Φ.obj H')).homology (n - p).toNat) := by
  obtain ⟨i⟩ := totalOn_single_iso Φ H p
  have := isIso_finsetComplexMap (Φ.map e.hom)
  exact ⟨(HomologicalComplex.homologyFunctor A _ n).mapIso i ≪≫
    HomologicalComplex.extendHomologyIso _ (ComplexShape.embeddingUpIntGE p)
      (show (ComplexShape.embeddingUpIntGE p).f (n - p).toNat = n by simp; omega) ≪≫
    (HomologicalComplex.homologyFunctor A _ (n - p).toNat).mapIso
      (asIso (FinsetComplex.map (Φ.map e.hom)))⟩

end Single

section Criterion

variable [Fintype ι] {P : A → Prop}

/-- **Criterion.** If `P` is closed under isomorphisms and extensions in exact sequences, holds for
zero objects and holds for the cohomology of the ordered complex of each cohomology object, it
holds for the cohomology of the Čech complex. -/
theorem prop_homology_totalOn (hiso : ∀ {X Y : A}, (X ≅ Y) → P X → P Y)
    (hzero : ∀ {X : A}, IsZero X → P X)
    (hext : ∀ {S : ShortComplex A}, S.Exact → P S.X₁ → P S.X₃ → P S.X₂)
    {a b : ℤ} (K : CochainComplex E ℤ) [K.IsGE a] [K.IsLE b]
    (hK : ∀ (p : ℤ) (q : ℕ), P ((FinsetComplex.complex (Φ.obj (K.homology p))).homology q))
    (n : ℤ) : P (((totalOn Φ (isUpperFamily_nonemptyFamily ι)).obj K).homology n) := by
  refine CochainComplex.prop_homology_of_bounded (totalOn Φ (isUpperFamily_nonemptyFamily ι))
    (fun S hS ↦ shortExact_map_totalOn Φ (isUpperFamily_nonemptyFamily ι) hS)
    (fun f _ ↦ quasiIso_totalOn_map Φ _ f) P hiso hzero hext
    (a := a) (b := b) K (fun p H ⟨e⟩ n ↦ ?_) n
  by_cases hn : p ≤ n
  · obtain ⟨i⟩ := homology_totalOn_single_iso Φ e hn
    exact hiso i.symm (hK p _)
  · exact hzero (ShortComplex.isZero_homology_of_isZero_X₂ _
      (isZero_totalOn_single Φ H (not_le.1 hn)))

omit [∀ s, PreservesFiniteLimits (Φ ⋙ (evaluation (Finset ι) A).obj s)]
  [∀ s, PreservesFiniteColimits (Φ ⋙ (evaluation (Finset ι) A).obj s)] in
/-- If the values at nonempty subsets are exact, the Čech complex of a complex with cohomology in
degrees `[a, b]` has cohomology in degrees `[a, b + card ι)`. -/
theorem isZero_homology_totalOn
    (hΦ : ∀ s ∈ nonemptyFamily ι, (valueAt Φ s).PreservesHomology) {a b : ℤ}
    (K : CochainComplex E ℤ) [K.IsGE a] [K.IsLE b] {n : ℤ}
    (hn : n < a ∨ b + Fintype.card ι ≤ n) :
    IsZero (((totalOn Φ (isUpperFamily_nonemptyFamily ι)).obj K).homology n) := by
  let T := totalOn Φ (isUpperFamily_nonemptyFamily ι)
  refine CochainComplex.induction_truncation (a := a) (b := b)
    (fun K ↦ IsZero ((T.obj K).homology n))
    ((T ⋙ HomologicalComplex.homologyFunctor _ _ n).map_isZero (isZero_zero _))
    (fun g _ ↦ ?_) (fun S hS h₁ h₃ ↦ ?_) K fun p H ⟨e⟩ ↦ ?_
  · have := quasiIso_totalOn_map_of_preservesHomology Φ (isUpperFamily_nonemptyFamily ι) hΦ g
    exact ⟨fun h ↦ h.of_iso (asIso (HomologicalComplex.homologyMap (T.map g) n)).symm,
      fun h ↦ h.of_iso (asIso (HomologicalComplex.homologyMap (T.map g) n))⟩
  · exact ((shortExact_map_totalOn_of_preservesHomology Φ (isUpperFamily_nonemptyFamily ι) hΦ
      hS).homology_exact₂ n).isZero_of_both_isZero h₁ h₃
  · by_cases hp : a ≤ p ∧ p ≤ b
    · by_cases hn' : p ≤ n
      · obtain ⟨i⟩ := homology_totalOn_single_iso Φ e hn'
        refine IsZero.of_iso (ShortComplex.isZero_homology_of_isZero_X₂ _
          ((IsZero.iff_id_eq_zero _).2 (FinsetComplex.hom_ext _ fun s hs ↦ ?_))) i
        have := s.card_le_univ
        omega
      · exact ShortComplex.isZero_homology_of_isZero_X₂ _
          (isZero_totalOn_single Φ H (not_le.1 hn'))
    · have hH : IsZero H := by
        refine IsZero.of_iso ?_ e
        rcases not_and_or.1 hp with h | h
        · exact K.isZero_of_isGE a p (not_le.1 h)
        · exact K.isZero_of_isLE b p (not_le.1 h)
      exact (HomologicalComplex.single _ _ p ⋙ T ⋙
        HomologicalComplex.homologyFunctor _ _ n).map_isZero hH

end Criterion

end CategoryTheory.AlternatingCech
