import Canon.Lemmas.DerivedGeometry.SingularSupport.AcyclicTransfer
import Canon.Lemmas.DerivedGeometry.SingularSupport.EvenVariables
import Canon.Lemmas.DerivedGeometry.SingularSupport.OddVariables
import Canon.Lemmas.DerivedGeometry.SingularSupport.PointAlgebra
import Canon.Lemmas.DerivedGeometry.SingularSupport.PointDerivations

/-!
# Bounded homology at a closed point

Let the classes of degree two act on a semifree module `F` with null-homotopic `p`-th powers.  If
the homology of `F` vanishes above `c`, that of its base change to a residue field of `H₀` at a
maximal ideal with `N` generators vanishes above `c + N + 2 p (s + N)`, where `s` classes generate.

* `DerivedGeometry.SemifreeModule.homologyVanishes_baseChange_comp`: two steps as one.
* `DerivedGeometry.FreeGenerators.homologyVanishes_residue`: the bound.
-/

universe u

open CategoryTheory CommDGAlgCat DerivedGeometry.DG DerivedGeometry.DGModule

namespace DerivedGeometry

attribute [local instance] CellExtension.order FreeGenerators.order

namespace SemifreeModule

variable {k : Type u} [CommRing k] {A B C : DGAlgCat.{u} k}

/-- Vanishing homology of a base change in two steps gives that of the composite base change. -/
theorem homologyVanishes_baseChange_comp (M : SemifreeModule A) (φ : A ⟶ B) (χ : B ⟶ C)
    (ψ : A ⟶ C) (h : φ ≫ χ = ψ) {n : ℤ}
    (hB : ((M.baseChange φ).baseChange χ).toDGModule.HomologyVanishes n) :
    (M.baseChange ψ).toDGModule.HomologyVanishes n := by
  subst h
  intro y hy
  obtain ⟨hym, hdy⟩ := AddSubgroup.mem_inf.1 hy
  let T := M.baseChangeSquare φ (φ ≫ χ) χ (𝟙 C)
  have hd := M.baseChangeSquare_d φ (φ ≫ χ) χ (𝟙 C) (Category.comp_id _)
  have hinj : Function.Injective T := fun a b h => Finsupp.ext fun i =>
    DFunLike.congr_fun (F := M.basis →₀ C.carrier) h i
  obtain ⟨v, hv, hdv⟩ := hB (AddSubgroup.mem_inf.2
    ⟨M.baseChangeSquare_mem φ (φ ≫ χ) χ (𝟙 C) hym, by
      change ((M.baseChange φ).baseChange χ).toDGModule.d (T y) = 0
      rw [← hd, show (M.baseChange (φ ≫ χ)).toDGModule.d y = 0 from hdy, map_zero]⟩)
  refine ⟨(show (M.baseChange (φ ≫ χ)).toDGModule.carrier from v), hv, hinj ?_⟩
  exact (hd _).trans ((congrArg _ (show T _ = v from Finsupp.ext fun _ => rfl)).trans hdv)

end SemifreeModule

variable {k : Type u} [Field k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k}

namespace FreeGenerators

/-- **The bound at a closed point.** -/
theorem homologyVanishes_residue [Fact (IsSemifree R)] (G : FreeGenerators R)
    (hR : ∀ e : ℤ, e < 0 → ∀ a ∈ R.obj.deg e, a = 0)
    (hex : ∀ (d : ℕ), 2 ≤ d → ∀ (N : Type u) [AddCommGroup N] [Module R.zeroHomology N]
      (z : G.Index →₀ N), (∀ i, G.degree i ≠ d → z i = 0) → G.linearDWith N z = 0 →
        ∃ w : G.Index →₀ N, (∀ i, G.degree i ≠ d + 1 → w i = 0) ∧ G.linearDWith N w = z)
    {s : ℕ} (ξ : Fin s → homCycles (differentials R) (DGModule.self R.obj) (-1))
    (hξ : ∀ x : DegreeTwoClass R,
      x ∈ Submodule.span R.zeroHomology (Set.range fun t => homClass (ξ t)))
    {m : Ideal R.zeroHomology} [m.IsMaximal] [Module.Finite k (R.zeroHomology ⧸ m)]
    {N : ℕ} (g : Fin N → R.zeroCycles) (hgm : ∀ i, R.toZeroHomology (g i) ∈ m)
    (hspan : m ≤ Ideal.span (Set.range fun i => R.toZeroHomology (g i)))
    (hdual : ∀ φ : G.Index → R.zeroHomology ⧸ m, (∀ i, G.degree i ≠ 1 → φ i = 0) →
      (∀ i, G.degree i = 2 →
        ((G.linearPart (R.obj.d (G.gen i))).sum fun j h => Ideal.Quotient.mk m h * φ j) = 0) →
      ∃ η : homCycles (differentials R) (DGModule.self R.obj) (-1), ∀ i, G.degree i = 1 →
        Ideal.Quotient.mk m (G.classZero ((derivationOfCycle η).1 (G.gen i))) = φ i)
    {F : SemifreeModule R.obj} {p : ℕ}
    (hnil : ∀ η, ∃ h ∈ DGModule.gradedHom F.toDGModule F.toDGModule (-2 * (p : ℤ) + 1),
      ∀ x, F.toDGModule.d (h x) + h (F.toDGModule.d x) =
        (⇑(F.chiMap (derivationOfCycle η)))^[p] x)
    {c : ℤ} (hF : ∀ n, c < n → F.toDGModule.HomologyVanishes n) {n : ℤ}
    (hn : c + N + 2 * p * (s + N) < n) :
    (F.baseChange (SemifreeModule.residueMap hR m).hom).toDGModule.HomologyVanishes n := by
  classical
  let _ : Field (R.zeroHomology ⧸ m) := Ideal.Quotient.field m
  -- first stage
  let E : CellExtension R := CellExtension.ofCycles R (fun _ : ULift.{u} (Fin N) => 1)
    (fun i => (g i.down).1) (fun i => by simpa using (g i.down).2.1) (fun i => (g i.down).2.2)
  have hpos : ∀ i, 1 ≤ E.degree i := fun _ => le_rfl
  obtain ⟨q, hq⟩ := E.exists_residueQuotientEquiv hR hpos (fun i => g i.down) (fun _ => rfl)
    (fun i => hgm i.down) (fun _ => rfl) (hspan.trans (Ideal.span_mono (by
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨i⟩, rfl⟩)))
  obtain ⟨ψ, hψ⟩ := E.exists_residue_factor hR (fun i => g i.down) (fun _ => rfl)
    (fun i => hgm i.down)
  have hF₁ : IsField E.total.zeroHomology :=
    q.symm.toMulEquiv.isField (Field.toIsField (R.zeroHomology ⧸ m))
  have : Module.Finite k E.total.zeroHomology := Module.Finite.equiv q.toLinearEquiv
  have hB₁ : ∀ e : ℤ, e < 0 → ∀ a ∈ E.total.obj.deg e, a = 0 := fun e he a ha =>
    (E.generators G).eq_zero_of_neg he ha
  obtain ⟨r, e, φ, η, δ, hr, he, hkill, hdual₁, hspan₁, hδη, hδe⟩ :=
    E.exists_dual_derivations G hR (fun _ => rfl) (fun i => (g i.down).1)
      (fun i => (g i.down).2.1) (fun _ => rfl) hF₁
      (E.surjective_mapZeroHomology_incl hR hpos) ξ hξ (fun φ h₁ h₂ => by
        obtain ⟨η, hη⟩ := hdual (fun i => q.symm (φ i))
          (fun i hi => by simp only [h₁ i hi, map_zero]) fun i hi => q.injective (by
            rw [map_finsuppSum, map_zero]
            refine Eq.trans (Finsupp.sum_congr fun j _ => ?_) (h₂ i hi)
            rw [map_mul, hq, AlgEquiv.apply_symm_apply])
        exact ⟨η, fun i hi => by rw [← hq, hη i hi, AlgEquiv.apply_symm_apply]⟩)
  -- second stage
  let E' : CellExtension E.total := CellExtension.ofCycles E.total
    (fun _ : ULift.{u} (Fin r) => 2) (fun l => e l.down)
    (fun l => by simpa using (he l.down).1) (fun l => (he l.down).2)
  have hpos' : ∀ l, 1 ≤ E'.degree l := fun _ => by change 1 ≤ 2; omega
  obtain ⟨χ, hχ, -⟩ := E'.exists_lift_zero ψ (fun l => e l.down) (fun _ => rfl) fun l =>
    eq_zero_of_mem_degreeZeroDeg one_ne_zero (ψ.hom.map_mem (he l.down).1)
  -- bounds
  have h₁ : ∀ j, c + N < j → (F.baseChange E.incl.hom).toDGModule.HomologyVanishes j :=
    fun j hj => CellExtension.homologyVanishes_baseChange_odd (E := E) (fun _ => rfl)
      (fun i => (g i.down).1) (fun _ => rfl) hF (by
        rw [show Nat.card E.Index = N from (Nat.card_congr Equiv.ulift).trans (Nat.card_fin N)]
        exact hj)
  choose b hb hbe using hδe
  have h₂ : ((F.baseChange E.incl.hom).baseChange E'.incl.hom).toDGModule.HomologyVanishes n := by
    refine CellExtension.homologyVanishes_baseChange_even (E := E') (fun _ => rfl)
      (fun l => e l.down) (fun _ => rfl) (fun l => δ l.down) (fun j l => b j.down l.down)
      (fun j l => hb j.down l.down) (fun j l => ?_) (p := p) (fun j => ?_) h₁ ?_
    · exact (hbe j.down l.down).trans
        (congrArg (· + _) (if_congr (ULift.down_inj) rfl rfl))
    · exact SemifreeModule.exists_homotopy_chiMap_baseChange E.incl.hom (fun a => hδη j.down a)
        (hnil (η j.down))
    · have hcard : (Fintype.card E'.Index : ℤ) ≤ s + N := by
        have h : Fintype.card E'.Index ≤ s + Fintype.card E.Index :=
          ((Fintype.card_congr Equiv.ulift).trans (Fintype.card_fin r)).trans_le hr
        rw [show Fintype.card E.Index = N from
          (Fintype.card_congr Equiv.ulift).trans (Fintype.card_fin N)] at h
        exact_mod_cast h
      have hp : 2 * (p : ℤ) * Fintype.card E'.Index ≤ 2 * p * (s + N) :=
        mul_le_mul_of_nonneg_left hcard (by positivity)
      linarith
  -- the zeroth homology of the second stage
  have : Nontrivial E'.total.zeroHomology := by
    let f : E'.total.zeroHomology →ₐ[k] R.zeroHomology ⧸ m :=
      Ideal.Quotient.liftₐ E'.total.zeroBoundaries
        (χ.hom.toAlgHom.comp E'.total.zeroCycles.val) fun z hz => by
          obtain ⟨y, -, hy⟩ := hz
          change χ.hom.toAlgHom z.1 = 0
          rw [← hy, χ.hom.map_d]
          rfl
    exact f.toRingHom.domain_nontrivial
  have hbij : Function.Bijective (mapZeroHomology E'.incl) := by
    let _ : Field E.total.zeroHomology := hF₁.toField
    exact ⟨(mapZeroHomology E'.incl).toRingHom.injective,
      E'.surjective_mapZeroHomology_incl hB₁ hpos'⟩
  have hF₂ : IsField E'.total.zeroHomology :=
    (AlgEquiv.ofBijective _ hbij).symm.toMulEquiv.isField hF₁
  have : Module.Finite k E'.total.zeroHomology :=
    Module.Finite.equiv (AlgEquiv.ofBijective _ hbij).toLinearEquiv
  let G' := E'.generators (E.generators G)
  have hlin := E'.exists_linearD_eq_of_dual (E.generators G) hbij
    (fun x hx => G'.exists_linearD_eq_of_isField hF₂ hx)
    (fun d hd M _ _ z hz hzd => E.exists_linearDWith_eq_of_lt G M (fun _ => by
      change 1 < d; omega) (fun N' => hex d hd N') z hz hzd)
    (fun _ => rfl) (fun l => e l.down) (fun _ => rfl) (fun j => φ j.down)
    (fun j => hkill j.down)
    (fun j l => (hdual₁ j.down l.down).trans (if_congr ULift.down_inj rfl rfl))
    (fun z hz hzd => by
      obtain ⟨w, hw, hzw⟩ := hspan₁ z hz hzd
      refine ⟨w, hw, hzw.trans (congrArg (· + _) ?_)⟩
      exact (Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl).symm)
  -- transfer
  have h₃ : ((F.baseChange E.incl.hom).baseChange ψ.hom).toDGModule.HomologyVanishes n := by
    refine SemifreeModule.homologyVanishes_baseChange_of_acyclicKernel (F.baseChange E.incl.hom)
      E'.incl.hom ψ.hom χ.hom (congrArg (fun f => f.hom) hχ) (fun j a ha => ?_)
      (fun j a ha h0 hda => exists_primitive_of_map_field G' hF₂ hlin χ j a ha h0 hda) h₂
    by_cases hj : j = 0
    · subst hj
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨z, rfl⟩ := toZeroHomology_surjective z
      refine ⟨E'.incl.hom.toAlgHom (E.incl.hom.toAlgHom z.1),
        E'.incl.hom.map_mem (E.incl.hom.map_mem z.2.1), ?_⟩
      rw [show χ.hom.toAlgHom (E'.incl.hom.toAlgHom (E.incl.hom.toAlgHom z.1)) =
          (SemifreeModule.residueMap hR m).hom.toAlgHom z.1 by
        rw [← hψ, ← hχ]; rfl]
      change Ideal.Quotient.mk m (R.toZeroHomology (zeroPartHom hR z.1)) = _
      rw [zeroPartHom_cycle]
    · exact ⟨0, zero_mem _, (map_zero _).trans (eq_zero_of_mem_degreeZeroDeg hj ha).symm⟩
  exact SemifreeModule.homologyVanishes_baseChange_comp F E.incl.hom ψ.hom _
    (congrArg (fun f => f.hom) hψ) h₃

end FreeGenerators

end DerivedGeometry
