import Canon.AlgebraicTopology.Spectrum.Symmetric.Linearization
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate

open CategoryTheory Limits MonoidalCategory Simplicial Opposite

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Linearization

/-- The constant simplicial set on two points. -/
abbrev twoPoints : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj (Fin 2)

/-- The vertex `b` of `twoPoints`. -/
def vertex (b : Fin 2) : 𝟙_ SSet.{0} ⟶ twoPoints where
  app _ := TypeCat.ofHom fun _ => b
  naturality _ _ _ := rfl

/-- The `0`-sphere `S⁰ = {0, 1}`, based at `0`. -/
def sphereZero : PointedSSet.{0} := Under.mk (vertex 0)

/-- The coefficients `ℤ`. -/
abbrev coeff : AddCommGrpCat.{0} := AddCommGrpCat.of (ULift.{0} ℤ)

/-- The summand of a chain of `twoPoints` at `b`, pushed to the point. -/
def projSummand (n : ℕ) : Fin 2 → (coeff ⟶ (𝟙_ SSet.{0}).chainComplex coeff |>.X n) :=
  ![0, (𝟙_ SSet.{0}).ιChainComplex (n := n) PUnit.unit]

/-- The `n`-th component of `C(S⁰) → C(∗)`. -/
def projF (n : ℕ) :
    (twoPoints.chainComplex coeff).X n ⟶ ((𝟙_ SSet.{0}).chainComplex coeff).X n :=
  Sigma.desc fun x : twoPoints _⦋n⦌ => projSummand n x

@[reassoc]
theorem ι_projF (n : ℕ) (x : twoPoints _⦋n⦌) :
    twoPoints.ιChainComplex x ≫ projF n = projSummand n x :=
  Sigma.ι_desc _ _

/-- `C(S⁰) → C(∗)`, killing the base vertex and sending the other to the point. -/
def proj : twoPoints.chainComplex coeff ⟶ (𝟙_ SSet.{0}).chainComplex coeff where
  f := projF
  comm' := by
    rintro _ n rfl
    refine SSet.chainComplex_hom_ext fun x => ?_
    have hδ (i : Fin (n + 2)) : twoPoints.δ i x = x := rfl
    simp only [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, Linear.smul_comp, hδ, ι_projF,
      ι_projF_assoc]
    have hx : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
    rcases hx x with h | h <;> rw [h]
    · simp [projSummand]
    · simp [projSummand]; rfl

/-- `C(S⁰) → C(∗)` kills the chains of the base vertex. -/
theorem vertex_zero_proj : SSet.chainComplexMap (vertex 0) coeff ≫ proj = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun n => SSet.chainComplex_hom_ext fun x => ?_
  simp only [HomologicalComplex.comp_f, SSet.ι_chainComplexMap_f_assoc, HomologicalComplex.zero_f,
    Limits.comp_zero]
  exact ι_projF n _

/-- `C(S⁰) → C(∗)` is a retraction of the chains of the other vertex. -/
theorem vertex_one_proj : SSet.chainComplexMap (vertex 1) coeff ≫ proj = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun n => SSet.chainComplex_hom_ext fun x => ?_
  simp only [HomologicalComplex.comp_f, SSet.ι_chainComplexMap_f_assoc, HomologicalComplex.id_f,
    Category.comp_id]
  exact ι_projF n _

/-- `C(S⁰)/C(∗) ≅ C(∗)`, through the non-base vertex. -/
def cokernelIso :
    cokernel (SSet.chainComplexMap (vertex 0) coeff) ≅ (𝟙_ SSet.{0}).chainComplex coeff where
  hom := cokernel.desc _ proj vertex_zero_proj
  inv := SSet.chainComplexMap (vertex 1) coeff ≫ cokernel.π _
  hom_inv_id := by
    refine coequalizer.hom_ext ?_
    rw [coequalizer_as_cokernel, cokernel.π_desc_assoc, Category.comp_id]
    refine HomologicalComplex.hom_ext _ _ fun n => SSet.chainComplex_hom_ext fun x => ?_
    have hc := congrArg (fun φ => (𝟙_ SSet.{0}).ιChainComplex (n := n) PUnit.unit ≫ φ.f n)
      (cokernel.condition (SSet.chainComplexMap (vertex 0) coeff))
    simp only [HomologicalComplex.comp_f, SSet.ι_chainComplexMap_f_assoc,
      HomologicalComplex.zero_f, Limits.comp_zero] at hc
    have hx : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
    simp only [proj, HomologicalComplex.comp_f, ι_projF_assoc]
    rcases hx x with h | h <;> rw [h]
    · simp only [projSummand, Matrix.cons_val_zero, zero_comp]
      exact hc.symm
    · simp only [projSummand, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        SSet.ι_chainComplexMap_f_assoc]
      rfl
  inv_hom_id := by
    rw [Category.assoc, cokernel.π_desc, vertex_one_proj]

/-- The reduced chains of `S⁰` are the chains of a point, `C̃(S⁰) ≅ C(∗)`. -/
def reducedIso :
    PointedSSet.reducedChainComplex sphereZero ≅ (𝟙_ SSet.{0}).chainComplex coeff :=
  cokernelIso

/-- The point is connected. -/
instance : (𝟙_ SSet.{0}).IsConnected :=
  (SSet.isConnected_iff_nonempty_unique _).2 ⟨{
    default := SSet.π₀.mk PUnit.unit
    uniq := fun x => by
      obtain ⟨⟨⟩, rfl⟩ := SSet.π₀.mk_surjective x
      rfl }⟩

/-- The point has no non-degenerate simplices above dimension `0`. -/
instance : (𝟙_ SSet.{0}).HasDimensionLT 1 where
  degenerate_eq_top n hn := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact Set.eq_univ_of_forall fun x => (𝟙_ SSet.{0}).σ_mem_degenerate 0 PUnit.unit

/-- `H₀(∗; ℤ) ≅ ℤ`. -/
def homologyZeroIso : (𝟙_ SSet.{0}).homology coeff 0 ≅ coeff :=
  asIso ((𝟙_ SSet.{0}).homology₀ε coeff)

/-- `Hₙ(∗; ℤ) = 0` for `n ≥ 1`. -/
theorem isZero_homology (n : ℕ) (hn : n ≠ 0) : IsZero ((𝟙_ SSet.{0}).homology coeff n) := by
  have hz : IsZero ((((𝟙_ SSet.{0}).normalizedChainComplex coeff)).homology n) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
      (ShortComplex.exact_of_isZero_X₂ _
        ((𝟙_ SSet.{0}).isZero_normalizedChainComplex_X_of_hasDimensionLT coeff n 1))
  exact hz.of_iso (asIso (HomologicalComplex.homologyMap
    ((𝟙_ SSet.{0}).toNormalizedChainComplex coeff) n))

/-- The `0`-sphere has reduced integral homology `ℤ` in dimension `0` and `0` elsewhere
(`H̃(S⁰) = H(∗)`): the sphere `S⁰` on which the degree of Exercise E.II.2 is defined.
See more: Schwede, Symmetric spectra, Exercise E.II.2. -/
def sphereZeroReducedHomology : PointedSSet.ReducedHomologyRankOne sphereZero where
  dim := 0
  gen := (((HomologicalComplex.homologyFunctor _ _ 0).mapIso reducedIso ≪≫
    homologyZeroIso).addCommGroupIsoToAddEquiv).trans AddEquiv.ulift
  vanish n hn := AddCommGrpCat.subsingleton_of_isZero
    ((isZero_homology n hn).of_iso ((HomologicalComplex.homologyFunctor _ _ n).mapIso reducedIso))

/-- The reduced homology of `S⁰` sits in dimension `0`. -/
theorem sphereZeroReducedHomology_dim : sphereZeroReducedHomology.dim = 0 := rfl

open SSet SSet.SymmetricSpectrumAb CartesianMonoidalCategory
open _root_.AlgebraicTopology

/-- The levels `S⁰, S¹, ∗, ∗, …` of the `1`-truncated sphere spectrum. -/
noncomputable def truncLevel (n : ℕ) : SSet.{0} :=
  match n with
  | 0 => SSet.SymmetricSpectrum.sphereSpectrum.{0}.X 0
  | 1 => SSet.SymmetricSpectrum.sphereSpectrum.{0}.X 1
  | _ + 2 => 𝟙_ SSet.{0}

/-- The levels above `1` are points. -/
theorem subsingleton_truncLevel (n : ℕ) (hn : 2 ≤ n) (k : SimplexCategoryᵒᵖ) :
    Subsingleton ((truncLevel n).obj k) := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 2 := ⟨n - 2, by omega⟩
  exact ⟨fun _ _ => rfl⟩

/-- The `1`-truncated sphere spectrum `τ_{≤1} S`, extended by points above level `1`. -/
noncomputable def truncSphere : SSet.SymmetricSpectrum.{0} where
  X := truncLevel
  base
    | 0 => SSet.SymmetricSpectrum.sphereSpectrum.{0}.base 0
    | 1 => SSet.SymmetricSpectrum.sphereSpectrum.{0}.base 1
    | _ + 2 => 𝟙 _
  act
    | 0 => SSet.SymmetricSpectrum.sphereSpectrum.{0}.act 0
    | 1 => SSet.SymmetricSpectrum.sphereSpectrum.{0}.act 1
    | _ + 2 => 1
  act_base
    | 0, γ => SSet.SymmetricSpectrum.sphereSpectrum.{0}.act_base 0 γ
    | 1, γ => SSet.SymmetricSpectrum.sphereSpectrum.{0}.act_base 1 γ
    | _ + 2, _ => toUnit_unique _ _
  σ
    | 0 => SSet.SymmetricSpectrum.sphereSpectrum.{0}.σ 0
    | _ + 1 => toUnit _
  σ_base
    | 0 => SSet.SymmetricSpectrum.sphereSpectrum.{0}.σ_base 0
    | _ + 1 => toUnit_unique _ _
  σ_boundary
    | 0 => SSet.SymmetricSpectrum.sphereSpectrum.{0}.σ_boundary 0
    | _ + 1 => toUnit_unique _ _
  equivariant n m γ τ k x v := by
    match n, m with
    | 0, 0 => exact SSet.SymmetricSpectrum.sphereSpectrum.{0}.equivariant 0 0 γ τ k x v
    | 0, 1 => exact SSet.SymmetricSpectrum.sphereSpectrum.{0}.equivariant 0 1 γ τ k x v
    | 1, 0 => exact SSet.SymmetricSpectrum.sphereSpectrum.{0}.equivariant 1 0 γ τ k x v
    | 0, m + 2 =>
      have := subsingleton_truncLevel (0 + (m + 2)) (by omega) k
      exact Subsingleton.elim _ _
    | 1, m + 1 =>
      have := subsingleton_truncLevel (1 + (m + 1)) (by omega) k
      exact Subsingleton.elim _ _
    | n + 2, m =>
      have := subsingleton_truncLevel (n + 2 + m) (by omega) k
      exact Subsingleton.elim _ _

/-- The symmetric spectrum of abelian groups `ℤ[τ_{≤1} S]`: `ℤ̃[S⁰]`, `ℤ̃[S¹]`, then `0`. -/
noncomputable def truncHZ : SymmetricSpectrumAb :=
  SSet.SymmetricSpectrum.linearizationAb truncSphere

/-- `ℤ̃[K] = 0` for a one-point `K`. -/
theorem subsingleton_reducedLinearization {K : Type} (k₀ : K) [Subsingleton K] :
    Subsingleton (ReducedLinearization ℤ K k₀) := by
  refine ⟨fun y z => ?_⟩
  obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨G, rfl⟩ := QuotientAddGroup.mk_surjective z
  refine (QuotientAddGroup.eq_iff_sub_mem).2 ⟨(F - G) k₀, ?_⟩
  ext x
  rw [Subsingleton.elim x k₀]
  simp

/-- The levels `Aₙ`, `n ≥ 2`, of `ℤ[τ_{≤1} S]` vanish. -/
theorem subsingleton_truncHZ (n : ℕ) (hn : 2 ≤ n) (k : SimplexCategoryᵒᵖ) :
    Subsingleton ((truncHZ.X n).obj k) :=
  have : Subsingleton ((truncSphere.X n).obj k) := subsingleton_truncLevel n hn k
  subsingleton_reducedLinearization _

/-- `S¹ = Δ[1]/∂Δ[1]` has no vertex off the base point. -/
instance isEmpty_openCube_one : IsEmpty (SSet.OpenCube.{0} 1 (op ⦋0⦌)) :=
  ⟨fun v => v.2 0 ((SSet.boundary_obj_eq_univ 0 1).symm ▸ Set.mem_univ _)⟩

/-- The vertices of `A₁ = ℤ̃[S¹]` vanish. -/
theorem subsingleton_truncHZ_one_zero : Subsingleton ((truncHZ.X 1).obj (op ⦋0⦌)) :=
  have : Subsingleton ((truncSphere.X 1).obj (op ⦋0⦌)) :=
    ⟨fun a b => match a, b with
      | none, none => rfl
      | some v, _ => isEmptyElim v
      | _, some v => isEmptyElim v⟩
  subsingleton_reducedLinearization _

/-- A vanishing level has vanishing normalized chains. -/
theorem isZero_normalized (n k : ℕ) (h : Subsingleton ((truncHZ.X n).obj (op ⦋k⦌))) :
    IsZero (((normalizedMooreComplex _).obj (truncHZ.levelModule n)).X k) :=
  @IsZero.of_mono_eq_zero _ _ _ _ _ (NormalizedMooreComplex.objX (truncHZ.levelModule n) k).arrow
    (Subobject.arrow_mono _) ((@ModuleCat.isZero_of_subsingleton _ _
      (ModuleCat.of ℤ ((truncHZ.X n).obj (op ⦋k⦌))) h).eq_of_tgt _ _)

/-- `S⁰` is a constant simplicial set, so `A₀ = ℤ̃[S⁰]` is constant. -/
theorem levelModule_zero_map {k : SimplexCategoryᵒᵖ} (θ : k ⟶ k) :
    (truncHZ.levelModule 0).map θ = 𝟙 _ := by
  have hθ : (fun z : (truncSphere.X 0).obj k => (truncSphere.X 0).map θ z) = id :=
    funext fun z => by
      cases z with
      | none => rfl
      | some v =>
        exact (dif_pos fun i => i.elim0 :
          SSet.OpenCube.normalize _ = some _).trans
            (congrArg some (Subtype.ext (funext fun i => i.elim0)))
  ext x
  obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective x
  change (QuotientAddGroup.mk (Finsupp.mapDomain
    (fun z : (truncSphere.X 0).obj k => (truncSphere.X 0).map θ z) F) :
    ReducedLinearization ℤ _ _) = QuotientAddGroup.mk F
  rw [hθ, Finsupp.mapDomain_id]

/-- The positive-degree normalized chains of the constant `A₀` vanish. -/
theorem isZero_normalized_zero_succ (k : ℕ) :
    IsZero (((normalizedMooreComplex _).obj (truncHZ.levelModule 0)).X (k + 1)) := by
  let X := truncHZ.levelModule 0
  refine @IsZero.of_mono_eq_zero _ _ _ _ _ (NormalizedMooreComplex.objX X (k + 1)).arrow
    (Subobject.arrow_mono _) ?_
  have h0 : (NormalizedMooreComplex.objX X (k + 1)).arrow ≫ X.δ (0 : Fin (k + 1)).succ = 0 := by
    rw [NormalizedMooreComplex.objX_add_one, ← Subobject.factorThru_arrow _ _
      (Subobject.finset_inf_arrow_factors Finset.univ _ (0 : Fin (k + 1)) (by simp)),
      Category.assoc,
      kernelSubobject_arrow_comp, comp_zero]
  have hid : X.δ (0 : Fin (k + 1)).succ ≫ X.σ 0 = 𝟙 _ := by
    rw [SimplicialObject.δ, SimplicialObject.σ, ← Functor.map_comp]
    exact levelModule_zero_map _
  rw [← Category.comp_id (NormalizedMooreComplex.objX X (k + 1)).arrow, ← hid,
    ← Category.assoc, h0]
  exact zero_comp

/-- `(N Aₙ)[-n] = 0` for `n ≥ 2`. -/
theorem isZero_shifted (n : ℕ) (hn : 2 ≤ n) : IsZero (truncHZ.shiftedNormalized n) := by
  have hN : IsZero ((normalizedMooreComplex _).obj (truncHZ.levelModule n)) :=
    (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun k =>
      (isZero_normalized n k (subsingleton_truncHZ n hn _)).eq_of_src _ _)
  exact (shiftFunctor _ (-(n : ℤ))).map_isZero
    ((ComplexShape.embeddingDownNat.extendFunctor _).map_isZero hN)

/-- `(N A₀)[0]` vanishes in degree `-1`. -/
theorem isZero_source : IsZero ((truncHZ.shiftedNormalized 0).X (-1)) :=
  (isZero_normalized_zero_succ 0).of_iso (truncHZ.shiftedNormalizedXIso 0 1 (-1) (by norm_num))

/-- `(N A₁)[-1]` vanishes in degree `1`. -/
theorem isZero_target : IsZero ((truncHZ.shiftedNormalized 1).X 1) :=
  (isZero_normalized 1 0 subsingleton_truncHZ_one_zero).of_iso
    (truncHZ.shiftedNormalizedXIso 1 0 1 (by norm_num))

/-- The chain map `(N A₀)[0] → (N A₁)[-1]`, the shuffle transition `N₀A₀ → N₁A₁` in
degree `0` (both complexes vanish in the neighbouring degrees). -/
noncomputable def transitionMap : truncHZ.shiftedNormalized 0 ⟶ truncHZ.shiftedNormalized 1 where
  f i := if h : i = 0 then (truncHZ.shiftedNormalizedXIso 0 0 i (by simp [h])).hom ≫
      truncHZ.transition 0 0 ≫ (truncHZ.shiftedNormalizedXIso 1 1 i (by simp [h])).inv else 0
  comm' i j hij := by
    have hij : j = i + 1 := hij.symm
    subst hij
    by_cases hi : i = 0
    · subst hi
      exact isZero_target.eq_of_tgt _ _
    · by_cases hj : i + 1 = 0
      · obtain rfl : i = -1 := by omega
        exact isZero_source.eq_of_src _ _
      · simp only [dif_neg hi, dif_neg hj, zero_comp, comp_zero]

/-- The `I`-functor on `m → n`: `𝟙` on `0, 1`, the transition on `0 → 1`, else `0`. -/
noncomputable def mapAux (m n : ℕ) : truncHZ.shiftedNormalized m ⟶ truncHZ.shiftedNormalized n :=
  match m, n with
  | 0, 0 => 𝟙 _
  | 0, 1 => transitionMap
  | 1, 1 => 𝟙 _
  | _, _ => 0

theorem mapAux_id (n : ℕ) : mapAux n n = 𝟙 _ := by
  rcases n with _ | _ | n
  · rfl
  · rfl
  · exact (isZero_shifted (n + 2) (by omega)).eq_of_tgt _ _

theorem mapAux_comp (l m n : ℕ) (hlm : l ≤ m) (hmn : m ≤ n) :
    mapAux l n = mapAux l m ≫ mapAux m n := by
  rcases n with _ | _ | n
  · obtain rfl : m = 0 := by omega
    obtain rfl : l = 0 := by omega
    exact (Category.comp_id _).symm
  · rcases m with _ | _ | m
    · obtain rfl : l = 0 := by omega
      exact (Category.id_comp _).symm
    · rcases l with _ | _ | l
      · exact (Category.comp_id _).symm
      · exact (Category.comp_id _).symm
      · omega
    · omega
  · exact (isZero_shifted (n + 2) (by omega)).eq_of_tgt _ _

theorem mapAux_succ (n k : ℕ) (i : ℤ) (h : i = n - k) :
    (truncHZ.shiftedNormalizedXIso n k i h).inv ≫ (mapAux n (n + 1)).f i ≫
      (truncHZ.shiftedNormalizedXIso (n + 1) (k + 1) i (by omega)).hom =
        truncHZ.transition n k := by
  rcases n with _ | n
  · rcases k with _ | k
    · obtain rfl : i = 0 := by simpa using h
      have e : (mapAux 0 (0 + 1)).f 0 = (truncHZ.shiftedNormalizedXIso 0 0 0 (by simp)).hom ≫
          truncHZ.transition 0 0 ≫ (truncHZ.shiftedNormalizedXIso 1 1 0 (by simp)).inv := by
        change transitionMap.f 0 = _
        dsimp only [transitionMap]
        rw [dif_pos rfl]
      rw [e]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    · exact (isZero_normalized_zero_succ k).eq_of_src _ _
  · exact (isZero_normalized (n + 1 + 1) (k + 1)
      (subsingleton_truncHZ _ (by omega) _)).eq_of_tgt _ _

theorem levelAct_one (n : ℕ) : truncHZ.levelAct n 1 = 𝟙 _ := by
  ext k x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg Iso.hom (map_one (truncHZ.act n))) k) x

theorem mapAux_perm (n : ℕ) (γ : Equiv.Perm (Fin n)) :
    mapAux n n = ((Equiv.Perm.sign γ : ℤˣ) : ℤ) • (shiftFunctor _ (-(n : ℤ))).map
      (HomologicalComplex.extendMap ((normalizedMooreComplex _).map (truncHZ.levelAct n γ))
        ComplexShape.embeddingDownNat) := by
  match n, γ with
  | n + 2, _ => exact (isZero_shifted (n + 2) (by omega)).eq_of_tgt _ _
  | 0, γ =>
    obtain rfl : γ = 1 := Subsingleton.elim _ _
    rw [levelAct_one, CategoryTheory.Functor.map_id, HomologicalComplex.extendMap_id,
      CategoryTheory.Functor.map_id, map_one, Units.val_one, one_smul]
    rfl
  | 1, γ =>
    obtain rfl : γ = 1 := Subsingleton.elim _ _
    rw [levelAct_one, CategoryTheory.Functor.map_id, HomologicalComplex.extendMap_id,
      CategoryTheory.Functor.map_id, map_one, Units.val_one, one_smul]
    rfl

theorem le_of_hom {m n : ℕ}
    (f : (show FinInjOmega.FinitePart from m) ⟶ (show FinInjOmega.FinitePart from n)) :
    m ≤ n := by
  simpa using Fintype.card_le_of_embedding (show Fin m ↪ Fin n from f.hom)

/-- The `I`-functor `n ↦ (N Aₙ)[-n]` of `A = ℤ[τ_{≤1} S]`, the linearized `1`-truncated sphere
spectrum: `(N A₀)[0] = ℤ` and `(N A₁)[-1] = ℤ` in degree `0`, joined by the shuffle transition
`N₀A₀ → N₁A₁`; the levels above `1` vanish. Its value at `0` is non-zero
(`not_isZero_shiftedNormalized_zero`); its colimit `CA` is `0`, as for every truncated spectrum.
See more: Schwede, Symmetric spectra, Exercise E.II.13 (with Exercise E.I.26 for `τ_{≤1}`). -/
noncomputable def truncChainIFunctor : truncHZ.ChainIFunctor where
  map {m n} _ := mapAux m n
  map_id n := mapAux_id n
  map_comp f g := mapAux_comp _ _ _ (le_of_hom f) (le_of_hom g)
  map_succ n k i h := mapAux_succ n k i h
  map_perm n γ := mapAux_perm n γ

/-- The non-base vertex of `S⁰`. -/
def sphereZeroVertex : (truncSphere.X 0).obj (op ⦋0⦌) :=
  (some ⟨fun i => i.elim0, fun i => i.elim0⟩ : Option (SSet.OpenCube.{0} 0 (op ⦋0⦌)))

/-- The vertex group `A₀[0] = ℤ̃[S⁰]₀ ≅ ℤ` of `ℤ[τ_{≤1} S]` is non-zero. -/
theorem nontrivial_truncHZ_zero : ¬ Subsingleton ((truncHZ.X 0).obj (op ⦋0⦌)) := by
  intro h
  have e := h.elim (QuotientAddGroup.mk (Finsupp.single sphereZeroVertex (1 : ℤ))) 0
  obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_zero_iff _).1 e
  have hne : (truncSphere.base 0).app (op ⦋0⦌) PUnit.unit ≠ sphereZeroVertex := fun h =>
    Option.some_ne_none _ (h : (none : Option (SSet.OpenCube.{0} 0 (op ⦋0⦌))) = some _).symm
  have := congrArg (fun F => F sphereZeroVertex) ha
  rw [Finsupp.singleAddHom_apply, Finsupp.single_eq_same] at this
  classical
  rw [Finsupp.single_apply, if_neg hne] at this
  exact zero_ne_one this

/-- The `I`-functor of `ℤ[τ_{≤1} S]` is non-zero: `(N A₀)[0]`, its value at `0`, is not `0`. -/
theorem not_isZero_shiftedNormalized_zero : ¬ IsZero (truncHZ.shiftedNormalized 0) := by
  intro hz
  have h0 : IsZero (((normalizedMooreComplex _).obj (truncHZ.levelModule 0)).X 0) :=
    ((HomologicalComplex.eval _ _ 0).map_isZero hz).of_iso
      (truncHZ.shiftedNormalizedXIso 0 0 0 (by simp)).symm
  have h1 : IsZero ((truncHZ.levelModule 0).obj (op ⦋0⦌)) :=
    h0.of_iso (asIso (⊤ : Subobject ((truncHZ.levelModule 0).obj (op ⦋0⦌))).arrow).symm
  exact nontrivial_truncHZ_zero (ModuleCat.subsingleton_of_isZero h1)

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Linearization
