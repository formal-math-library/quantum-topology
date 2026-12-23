import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GoodFiltration
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Growth
import Canon.Lemmas.RingTheory.GrowthDimension

/-!
# The graded module of a module of bounded growth

A growth filtration of a module induces one on the graded module of any good filtration, with no
larger dimensions. Hence a finitely generated module of growth `d` has a characteristic variety
of dimension at most `d`.
-/

noncomputable section

open MvPolynomial Module

/-- A map with a smaller kernel has images of larger dimension. -/
theorem Submodule.finrank_map_le_finrank_map {k V W W' : Type*} [Field k] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']
    (p : Submodule k V) [Module.Finite k p] {f : V →ₗ[k] W} {f' : V →ₗ[k] W'}
    (h : p ⊓ LinearMap.ker f ≤ LinearMap.ker f') :
    finrank k (p.map f') ≤ finrank k (p.map f) := by
  have e := LinearMap.finrank_range_add_finrank_ker (f.domRestrict p)
  have e' := LinearMap.finrank_range_add_finrank_ker (f'.domRestrict p)
  rw [LinearMap.range_domRestrict] at e e'
  have hle : LinearMap.ker (f.domRestrict p) ≤ LinearMap.ker (f'.domRestrict p) :=
    fun x hx => h ⟨x.2, hx⟩
  have := Submodule.finrank_mono hle
  omega

namespace DifferentialFrame

variable {k R D : Type*} [Field k] [CommRing R] [Algebra k R] [Ring D] [Algebra k D]
  {n : ℕ} {Φ : DifferentialFrame R D n} {M : Type*} [AddCommGroup M] [Module k M] [Module D M]
  [IsScalarTower k D M] {σ : Type*} [Finite σ] {g : σ → R}

omit [Finite σ] in
/-- The symbols are a quotient of a polynomial algebra over the field. -/
theorem aeval_symbol_surjective (hg : Algebra.adjoin k (Set.range g) = ⊤) :
    Function.Surjective (aeval (R := k) (Sum.elim (fun s => C (g s)) X) :
      MvPolynomial (σ ⊕ Fin n) k →ₐ[k] MvPolynomial (Fin n) R) := by
  intro s
  induction s using MvPolynomial.induction_on with
  | C r =>
    have hr : r ∈ Algebra.adjoin k (Set.range g) := hg ▸ trivial
    rw [Algebra.adjoin_range_eq_range_aeval] at hr
    obtain ⟨q, rfl⟩ := hr
    refine ⟨rename Sum.inl q, ?_⟩
    rw [aeval_rename]
    exact (comp_aeval_apply g (IsScalarTower.toAlgHom k R (MvPolynomial (Fin n) R)) q).symm
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ _ _⟩
  | mul_X p i hp =>
    obtain ⟨a, rfl⟩ := hp
    exact ⟨a * X (Sum.inr i), by rw [map_mul, aeval_X, Sum.elim_inr]⟩

/-- A finitely generated module of growth `d` has a characteristic variety of dimension at most
`d`. -/
theorem HasGrowth.ringKrullDim_le {d : ℕ} (h : Φ.HasGrowth k g M d)
    (hk : ∀ c, Φ.coeff (algebraMap k R c) = algebraMap k D c)
    (hg : Algebra.adjoin k (Set.range g) = ⊤) {G : Φ.Filtration M} (hG : G.IsGood) :
    ringKrullDim (MvPolynomial (Fin n) R ⧸ Module.annihilator (MvPolynomial (Fin n) R) G.Gr) ≤
      d := by
  classical
  obtain ⟨F, c, hF, hc⟩ := h
  let := Module.compHom G.Gr (algebraMap k (MvPolynomial (Fin n) R))
  have : IsScalarTower k (MvPolynomial (Fin n) R) G.Gr :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let L : ∀ p, ↥(G.levelSubspace hk (p + 1)) →ₗ[k] G.Gr := fun p =>
    { toFun := fun x => G.cls p ⟨x, x.2⟩
      map_add' := fun x y => (congrArg _ rfl).trans (map_add (G.cls p) ⟨x, x.2⟩ ⟨y, y.2⟩)
      map_smul' := fun a x => by
        show G.cls p _ = algebraMap k (MvPolynomial (Fin n) R) a • G.cls p _
        rw [IsScalarTower.algebraMap_apply k R, MvPolynomial.algebraMap_eq,
          G.smul_cls (isHomogeneous_C _ _)]
        exact G.cls_congr (zero_add p).symm (by
          show a • (x : M) = Φ.nf (C (algebraMap k R a)) • (x : M)
          rw [nf_C, hk, algebraMap_smul]) }
  let K : ℕ → ℕ → Submodule k G.Gr := fun j p =>
    ((F j).comap (G.levelSubspace hk (p + 1)).subtype).map (L p)
  let V : ℕ → Submodule k G.Gr := fun j => ⨆ p, K j p
  have hmem : ∀ {j p} (x : G.level (p + 1)), (x : M) ∈ F j → G.cls p x ∈ V j := fun {j p} x hx =>
    Submodule.mem_iSup_of_mem p ⟨⟨x, x.2⟩, hx, rfl⟩
  have hVmono : Monotone V := fun a b hab => iSup_mono fun p =>
    Submodule.map_mono (Submodule.comap_mono (hF.mono hab))
  -- dimensions
  have hfinF : ∀ j p, Module.Finite k ↥((F j).comap (G.levelSubspace hk p).subtype) := fun j p =>
    have := hF.finite j
    Module.Finite.of_injective
      ((G.levelSubspace hk p).subtype.restrict (p := (F j).comap (G.levelSubspace hk p).subtype)
        (q := F j) fun _ h => h)
      fun a b hab => Subtype.ext (Subtype.ext (congrArg Subtype.val hab :))
  have hVdim : ∀ j, Module.Finite k (V j) ∧ finrank k (V j) ≤ c * (j + 1) ^ d := by
    intro j
    have := hF.finite j
    obtain ⟨P, hP⟩ : ∃ P, ∀ m ∈ F j, m ∈ G.level P := by
      obtain ⟨S, hS⟩ := Module.Finite.iff_fg.1 this
      choose e he using G.exhaustive
      refine ⟨S.sup e, fun m hm => ?_⟩
      rw [← hS] at hm
      exact (Submodule.span_le (p := G.levelSubspace hk (S.sup e))).2
        (fun x hx => G.mono' (Finset.le_sup hx) (he x)) hm
    have hbot : ∀ p, P ≤ p → K j p = ⊥ := fun p hp => by
      rw [eq_bot_iff]
      rintro _ ⟨x, hx, rfl⟩
      exact (G.cls_eq_zero_iff _).2 (G.mono' hp (hP _ hx))
    have hle : V j ≤ (Finset.range P).sup (K j) := iSup_le fun p => by
      by_cases hp : p < P
      · exact Finset.le_sup (Finset.mem_range.2 hp)
      · rw [hbot p (not_lt.1 hp)]
        exact bot_le
    have key : ∀ Q, Module.Finite k ↥((Finset.range Q).sup (K j)) ∧
        finrank k ↥((Finset.range Q).sup (K j)) ≤
          finrank k ↥((F j).comap (G.levelSubspace hk Q).subtype) := by
      intro Q
      induction Q with
      | zero =>
        rw [Finset.range_zero, Finset.sup_empty]
        exact ⟨inferInstance, by simp⟩
      | succ Q ih =>
        obtain ⟨ih1, ih2⟩ := ih
        rw [Finset.range_add_one, Finset.sup_insert]
        have := hfinF j (Q + 1)
        have := hfinF j Q
        refine ⟨inferInstance, (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_⟩
        set U := (F j).comap (G.levelSubspace hk (Q + 1)).subtype
        have e := LinearMap.finrank_range_add_finrank_ker ((L Q).domRestrict U)
        rw [LinearMap.range_domRestrict] at e
        have hker : finrank k ↥((F j).comap (G.levelSubspace hk Q).subtype) ≤
            finrank k (LinearMap.ker ((L Q).domRestrict U)) := by
          refine LinearMap.finrank_le_finrank_of_injective (f :=
            { toFun := fun x => ⟨⟨⟨x.1.1, G.mono' Q.le_succ x.1.2⟩, x.2⟩,
                (G.cls_eq_zero_iff _).2 x.1.2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }) ?_
          intro a b hab
          exact Subtype.ext (Subtype.ext (congrArg (fun x => x.1.1.1) hab :))
        have : finrank k (K j Q) = finrank k (U.map (L Q)) := rfl
        omega
    obtain ⟨key1, key2⟩ := key P
    refine ⟨Submodule.finiteDimensional_of_le hle, (Submodule.finrank_mono hle).trans (key2.trans
      ((LinearMap.finrank_le_finrank_of_injective (f := (G.levelSubspace hk P).subtype.restrict
        (p := (F j).comap (G.levelSubspace hk P).subtype) (q := F j) fun _ h => h)
        fun a b hab => Subtype.ext (Subtype.ext (congrArg Subtype.val hab :))).trans (hc j)))⟩
  -- the variables move `V` one step
  have hstep : ∀ (v : σ ⊕ Fin n) j, ∀ y ∈ V j,
      Sum.elim (fun s => C (g s)) X v • y ∈ V (j + 1) := by
    intro v j y hy
    induction hy using Submodule.iSup_induction' with
    | mem p y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      rcases v with s | i
      · show C (g s) • G.cls p ⟨x, x.2⟩ ∈ _
        rw [G.smul_cls (isHomogeneous_C _ _)]
        exact hmem _ (by simpa using hF.coeff_mem s j _ hx)
      · show (X i : MvPolynomial (Fin n) R) • G.cls p ⟨x, x.2⟩ ∈ _
        rw [G.smul_cls (isHomogeneous_X R i)]
        exact hmem _ (by simpa using hF.op_mem i j _ hx)
    | zero => rw [smul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  set ψ : MvPolynomial (σ ⊕ Fin n) k →ₐ[k] MvPolynomial (Fin n) R :=
    aeval (Sum.elim (fun s => C (g s)) X) with hψdef
  have hψ : Function.Surjective ψ := aeval_symbol_surjective hg
  have hmon : ∀ (a : σ ⊕ Fin n →₀ ℕ) j, ∀ y ∈ V j,
      ψ (monomial a 1) • y ∈ V (j + a.degree) := by
    intro a
    induction a using Finsupp.induction with
    | zero => intro j y hy; simpa using hy
    | single_add v m a _ hm ih =>
      clear hm
      induction m with
      | zero => simpa using ih
      | succ m ihm =>
        intro j y hy
        have e : monomial (Finsupp.single v (m + 1) + a) (1 : k) =
            X v * monomial (Finsupp.single v m + a) 1 := by
          rw [monomial_single_add, monomial_single_add, pow_succ']
          ring
        rw [e, map_mul, mul_smul, hψdef, aeval_X, ← hψdef, map_add, Finsupp.degree_single,
          show j + (m + 1 + a.degree) = j + (m + a.degree) + 1 by omega]
        refine hstep v _ _ ?_
        have := ihm j y hy
        rwa [map_add, Finsupp.degree_single] at this
  have hVexh : ∀ y, ∃ j, y ∈ V j := fun y => by
    induction y using G.gr_induction with
    | zero => exact ⟨0, zero_mem _⟩
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ⟨max a b, add_mem (hVmono (le_max_left a b) ha) (hVmono (le_max_right a b) hb)⟩
    | cls p x => exact (hF.exhaustive x).imp fun j hj => hmem x hj
  have : Module.Finite (MvPolynomial (Fin n) R) G.Gr := hG
  obtain ⟨l, y, hy⟩ := Module.Finite.exists_fin (R := MvPolynomial (Fin n) R) (M := G.Gr)
  choose e he using fun i => hVexh (y i)
  set J := Finset.univ.sup e
  set I := (Module.annihilator (MvPolynomial (Fin n) R) G.Gr).comap ψ
  let τ : MvPolynomial (σ ⊕ Fin n) k →ₗ[k] Fin l → G.Gr :=
    { toFun := fun b i => ψ b • y i
      map_add' := fun a b => funext fun i => by simp [add_smul]
      map_smul' := fun r b => funext fun i => by simp }
  have hker : ∀ b, τ b = 0 → b ∈ I := fun b hb => by
    show ψ b ∈ Module.annihilator _ _
    rw [Module.mem_annihilator]
    intro z
    have hz : z ∈ Submodule.span (MvPolynomial (Fin n) R) (Set.range y) := hy ▸ trivial
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact congrFun hb i
    | zero => rw [smul_zero]
    | add u v _ _ hu hv => rw [smul_add, hu, hv, add_zero]
    | smul r u _ hu => rw [smul_comm, hu, smul_zero]
  have hbound : ∀ j, finrank k ((restrictTotalDegree (σ ⊕ Fin n) k j).map
      (Ideal.Quotient.mkₐ k I).toLinearMap) ≤ l * (c * (J + 1) ^ d) * (j + 1) ^ d := by
    intro j
    refine le_trans (Submodule.finrank_map_le_finrank_map _ (f := τ)
      (f' := (Ideal.Quotient.mkₐ k I).toLinearMap)
      fun b hb => Ideal.Quotient.eq_zero_iff_mem.2 (hker b hb.2)) ?_
    have := fun i : Fin l => (hVdim (J + j)).1
    have hmap : (restrictTotalDegree (σ ⊕ Fin n) k j).map τ ≤
        Submodule.pi Set.univ fun _ : Fin l => V (J + j) := by
      rintro _ ⟨b, hb, rfl⟩ i -
      show ψ b • y i ∈ _
      rw [b.as_sum, map_sum, Finset.sum_smul]
      refine Submodule.sum_mem _ fun a ha => ?_
      rw [show monomial a (MvPolynomial.coeff a b) = MvPolynomial.coeff a b • monomial a 1 by simp [smul_monomial], map_smul,
        smul_assoc]
      exact Submodule.smul_mem _ _ (hVmono (Nat.add_le_add_left
        ((le_totalDegree ha).trans ((mem_restrictTotalDegree _ _ _).1 hb)) J)
        (hmon a J _ (hVmono (Finset.le_sup (Finset.mem_univ i)) (he i))))
    let inc : (Fin l → V (J + j)) →ₗ[k] Fin l → G.Gr := (V (J + j)).subtype.compLeft (Fin l)
    refine (Submodule.finrank_mono (show _ ≤ LinearMap.range inc from hmap.trans fun z hz =>
      ⟨fun i => ⟨z i, hz i trivial⟩, rfl⟩)).trans ((LinearMap.finrank_range_le _).trans ?_)
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_assoc, mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ ((hVdim _).2.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by nlinarith) d)))
  refine le_trans ?_ (ringKrullDim_quotient_le_of_finrank_le I hbound)
  exact ringKrullDim_le_of_surjective (Ideal.quotientMap _ ψ.toRingHom le_rfl)
    (Ideal.quotientMap_surjective hψ)

end DifferentialFrame
