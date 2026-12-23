import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIsoHomology
import Canon.Lemmas.DerivedGeometry.SupportConditions.DiagonalResolution
import Canon.Lemmas.DerivedGeometry.SupportConditions.KoszulDualExactCoherent
import Canon.Lemmas.DerivedGeometry.SupportConditions.KoszulDualExactShift
import Canon.Lemmas.DerivedGeometry.SupportConditions.StageRetract
import Canon.Lemmas.DerivedGeometry.SupportConditions.TotalisedResolution

/-!
# A chart module is built from its pull-back of its push-forward

Along a flat groupoid with the diagonal of finite projective dimension, a finitely generated
graded module is resolved by a retract of a finite complex of copies of its pull-back of its
push-forward.  Its Koszul dual is coherent, so what resolves it factors through a stage of that
complex: a finite complex of finitely generated submodules.  So it lies in every class closed
under cofibres and retracts that contains what resolves the Koszul duals of those submodules.

## Main results

* `DerivedGeometry.SupportConditions.prop_of_diagonal_stages`.
-/

universe u

open CategoryTheory TensorProduct DirectSum

namespace DerivedGeometry.SupportConditions

open DGModule (quasiIsomorphisms homClass homCycleOfHom homId)

/-- Finitely generated members that contain given finite sets and are carried into one another
by maps that lower an ordered index. -/
theorem exists_triangular_stages {P L : Type u} [CommRing P] [AddCommGroup L] [Module P L]
    {S : Submodule P L → Prop}
    (hS : ∀ E : Finset L, ∃ T : Submodule P L, (E : Set L) ⊆ T ∧ S T ∧ T.FG) :
    ∀ (r : ℕ) (f : Fin r → Fin r → (L →ₗ[P] L)) (E : Fin r → Finset L),
      ∃ T : Fin r → Submodule P L, ∀ j, S (T j) ∧ (E j : Set L) ⊆ T j ∧ (T j).FG ∧
        ∀ i, i < j → ∀ v ∈ T j, f i j v ∈ T i := by
  classical
  intro r
  induction r with
  | zero => exact fun _ _ => ⟨fun j => j.elim0, fun j => j.elim0⟩
  | succ r ih =>
    intro f E
    obtain ⟨T, hT⟩ := ih (fun i j => f i.succ j.succ) fun j => E j.succ
    choose gen hgen using fun j => (hT j).2.2.1
    obtain ⟨T₀, hE₀, hS₀, hT₀⟩ :=
      hS (E 0 ∪ Finset.univ.biUnion fun j => (gen j).image (f 0 j.succ))
    refine ⟨Fin.cons T₀ T, fun j => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · refine ⟨by simpa using hS₀, fun x hx => ?_, by simpa using hT₀,
        fun i hi => absurd hi (Fin.not_lt_zero i)⟩
      simpa using hE₀ (Finset.mem_union_left _ hx)
    · refine ⟨by simpa using (hT j).1, by simpa using (hT j).2.1, by simpa using (hT j).2.2.1,
        fun i => ?_⟩
      refine Fin.cases (fun _ v hv => ?_) (fun i hij v hv => ?_) i
      · have hle : T j ≤ T₀.comap (f 0 j.succ) := by
          rw [← hgen j, Submodule.span_le]
          exact fun x hx => hE₀ (Finset.mem_union_right _ (Finset.mem_biUnion.2
            ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ hx⟩))
        simpa using hle (show v ∈ T j by simpa using hv)
      · simpa using (hT j).2.2.2 i (Fin.succ_lt_succ_iff.1 hij) v (by simpa using hv)

variable {C C₁ : Type u} [CommRing C] [CommRing C₁] [Algebra C C₁] {n : ℕ}
  {σ : C →+* C₁} {g : Fin n → Fin n → C₁}
  {N : Type u} [AddCommGroup N] [Module C N] [Module (MvPolynomial (Fin n) C) N]
  [IsScalarTower C (MvPolynomial (Fin n) C) N]

namespace TwistedTensor

theorem map_finsetSum_apply {ι : Type*} {T T' : Type u} [AddCommGroup T] [Module C₁ T] [Module C T]
    [IsScalarTower C C₁ T] [AddCommGroup T'] [Module C₁ T'] [Module C T'] [IsScalarTower C C₁ T']
    (s : Finset ι) (φ : ι → (T →ₗ[C₁] T')) (z : TwistedTensor σ g T N) :
    map (∑ j ∈ s, φ j) z = ∑ j ∈ s, map (φ j) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [map_zero_apply]
  | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, map_add_apply, ih]

variable (σ g N) in
/-- Twisting by a finite free module gives a finite power. -/
noncomputable def piEquiv (r : ℕ) :
    TwistedTensor σ g (Fin r → C₁) N ≃ₗ[MvPolynomial (Fin n) C]
      (Fin r → TwistedTensor σ g C₁ N) where
  toLinearMap := LinearMap.pi fun j => map (LinearMap.proj j)
  invFun η := ∑ j, map (LinearMap.single C₁ (fun _ : Fin r => C₁) j) (η j)
  left_inv z := by
    change ∑ j, map (LinearMap.single C₁ (fun _ : Fin r => C₁) j) (map (LinearMap.proj j) z) = z
    simp only [map_comp_apply]
    rw [← map_finsetSum_apply, show ∑ j, LinearMap.single C₁ (fun _ : Fin r => C₁) j ∘ₗ
      LinearMap.proj j = LinearMap.id from LinearMap.ext fun w => by
        simpa using Finset.univ_sum_single w, map_id_apply]
  right_inv η := funext fun i => by
    change map (LinearMap.proj i) (∑ j, map (LinearMap.single C₁ (fun _ : Fin r => C₁) j) (η j)) = _
    rw [map_sum, Finset.sum_eq_single i (fun l _ hl => by
      rw [map_comp_apply, LinearMap.proj_comp_single_ne C₁ (fun _ : Fin r => C₁) i l hl.symm,
        map_zero_apply]) (by simp), map_comp_apply,
      LinearMap.proj_comp_single_same C₁ (fun _ : Fin r => C₁) i, map_id_apply]

theorem piEquiv_symm_apply (r : ℕ) (η : Fin r → TwistedTensor σ g C₁ N) :
    (piEquiv σ g N r).symm η =
      ∑ j, map (LinearMap.single C₁ (fun _ : Fin r => C₁) j) (η j) :=
  rfl

/-- A map of finite free modules, read in the coordinates, is its matrix. -/
theorem piEquiv_map_symm_apply {r : ℕ} (a : (Fin r → C₁) →ₗ[C₁] (Fin r → C₁))
    (η : Fin r → TwistedTensor σ g C₁ N) (i : Fin r) :
    piEquiv σ g N r (map a ((piEquiv σ g N r).symm η)) i =
      ∑ l, map ((a (Pi.single l 1) i) • LinearMap.id) (η l) := by
  rw [piEquiv_symm_apply, map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  change map (LinearMap.proj i) (map a (map _ (η l))) = _
  rw [map_comp_apply, map_comp_apply]
  refine congrArg (fun φ => map φ (η l)) (LinearMap.ext_ring ?_)
  simp

variable (σ g) in
/-- Twisting by the identities changes nothing. -/
theorem exists_diagonalEquiv (G : PolyGrading C n N) [Module C₁ C] [IsScalarTower C C₁ C]
    (hσ : ∀ c x : C, σ c • x = c * x) (hg : ∀ i j x, g i j • x = if i = j then x else (0 : C)) :
    ∃ Φ : TwistedTensor σ g C N →ₗ[MvPolynomial (Fin n) C] N,
      Function.Bijective Φ ∧ ∀ m, ∀ z ∈ piece σ g G m, Φ z ∈ G.piece m := by
  let e : TwistedTensor σ g C N ≃+ N :=
    (toTensor σ g C N).trans (TensorProduct.lid C N).toAddEquiv
  have he : ∀ (p : MvPolynomial (Fin n) C) z, e (p • z) = p • e z := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c =>
      intro z
      change TensorProduct.lid C N (toTensor σ g C N (MvPolynomial.C c • z)) = _
      rw [toTensor_smul, twistHom, MvPolynomial.eval₂Hom_C]
      change TensorProduct.lid C N (action C C₁ n C N (σ c ⊗ₜ 1) (toTensor σ g C N z)) =
        MvPolynomial.C c • TensorProduct.lid C N (toTensor σ g C N z)
      induction toTensor σ g C N z with
      | zero => simp
      | add a b ha hb => simp only [map_add, smul_add, ha, hb]
      | tmul t v =>
        rw [action_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul, hσ, mul_smul,
          ← MvPolynomial.algebraMap_eq, algebraMap_smul]
    | add p q hp hq => exact fun z => by rw [add_smul, map_add, hp, hq, add_smul]
    | mul_X p i hp =>
      intro z
      rw [mul_smul, hp, mul_smul]
      refine congrArg _ ?_
      change TensorProduct.lid C N (toTensor σ g C N ((MvPolynomial.X i : MvPolynomial _ C) • z)) =
        (MvPolynomial.X i : MvPolynomial _ C) • TensorProduct.lid C N (toTensor σ g C N z)
      rw [toTensor_smul, twistHom, MvPolynomial.eval₂Hom_X', map_sum, LinearMap.sum_apply]
      induction toTensor σ g C N z with
      | zero => simp
      | add a b ha hb => simp only [map_add, smul_add, Finset.sum_add_distrib, ha, hb]
      | tmul t v =>
        rw [map_sum, Finset.sum_eq_single i (fun j _ hj => by
            rw [action_tmul, hg, if_neg hj.symm, TensorProduct.zero_tmul, map_zero]) (by simp),
          action_tmul, hg, if_pos rfl, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
          smul_comm]
  refine ⟨{ toFun := e, map_add' := map_add e, map_smul' := he }, e.bijective, fun m z hz => ?_⟩
  obtain ⟨w, hw⟩ := hz
  change TensorProduct.lid C N (toTensor σ g C N z) ∈ G.piece m
  rw [← hw]
  clear hw
  induction w with
  | zero => simp
  | add a b ha hb => simp only [map_add]; exact add_mem ha hb
  | tmul t v =>
    rw [LinearMap.lTensor_tmul, TensorProduct.lid_tmul]
    exact Submodule.smul_mem _ _ v.2

end TwistedTensor

variable {k : Type u} [CommRing k] [Algebra k C] {R : CommDGAlgCat.{u} k}

open TwistedTensor PolyGrading in
/-- **A chart module is built from the stages of the pull-back of its push-forward.**  The flat
map `C → C₁` and `σ` are the two ends of the arrows of a groupoid, `ε` the identities, along
which `C` has finite projective dimension, and `g` the change of coordinates.  If every finite
subset of the twist of `M` along the arrows lies in a finitely generated homogeneous submodule
whose shifts have resolved Koszul duals in a class closed under cofibres and retracts, then the
resolved Koszul dual of `M` is in the class. -/
theorem prop_of_diagonal_stages [IsNoetherianRing C] [IsNoetherianRing C₁] [Module.Flat C C₁]
    (ε : C₁ →+* C) (hε : ∀ c, ε (algebraMap C C₁ c) = c) (hσ : ∀ c, ε (σ c) = c)
    (hg : ∀ i j, ε (g i j) = if i = j then 1 else 0) (D : ℕ)
    (hC : letI := Module.compHom C ε
      HasProjectiveDimensionLT (ModuleCat.of C₁ C) (D + 1))
    (ρ : R.obj ⟶ (exteriorDG k C (Fin n → C)).obj)
    (hρ : ∀ c : C, ∃ a ∈ R.obj.deg 0, R.obj.d a = 0 ∧
      ρ.toAlgHom a = algebraMap C (ExteriorAlgebra C (Fin n → C)) c)
    [IsNoetherianRing (CommDGAlgCat.zeroHomology R)]
    (hR : ∀ e < 0, R.obj.deg e = ⊥) (hfin : ∀ l, (DGModule.self R.obj).HasFiniteHomology l)
    {Q : SemifreeModule R.obj → Prop} (hQ : SemifreeModule.IsCofibreClosed Q)
    (hret : ∀ {L L' : SemifreeModule R.obj} (a : L.toDGModule ⟶ L'.toDGModule)
      (b : L'.toDGModule ⟶ L.toDGModule),
      homClass (homCycleOfHom (a ≫ b)) = homId L.toDGModule → Q L' → Q L)
    (G : PolyGrading C n N) [Module.Finite (MvPolynomial (Fin n) C) N]
    (hstage : ∀ E : Finset (TwistedTensor σ g C₁ N),
      ∃ (T : Submodule (MvPolynomial (Fin n) C) (TwistedTensor σ g C₁ N))
        (hT : (grading σ g C₁ G).IsHomogeneous T),
        (E : Set (TwistedTensor σ g C₁ N)) ⊆ T ∧ T.FG ∧ ∀ (a : ℤ) (L : SemifreeModule R.obj)
          (π : L.toDGModule ⟶ ((hT.sub.shift a).koszulDual k).restrictScalars ρ),
          quasiIsomorphisms R.obj π → Q L)
    {c : SemifreeModule R.obj} {q : c.toDGModule ⟶ (G.koszulDual k).restrictScalars ρ}
    (hq : quasiIsomorphisms R.obj q) : Q c := by
  classical
  let _ := Module.compHom C ε
  have hsmul : ∀ (x : C₁) (y : C), x • y = ε x * y := fun _ _ => rfl
  have : IsScalarTower C C₁ C := ⟨fun c x y => by
    simp only [hsmul, Algebra.smul_def, map_mul, hε, mul_assoc]
    rfl⟩
  have : Module.Finite C₁ C := Module.Finite.of_surjective
    (LinearMap.toSpanSingleton C₁ C 1) fun c => ⟨algebraMap C C₁ c, by
      rw [LinearMap.toSpanSingleton_apply, hsmul, hε, mul_one]⟩
  obtain ⟨r, deg, a, e, ψ, hadeg, hedeg, hψdeg, haa, hae, hee, hψe, hψa, hsurj, hex⟩ :=
    exists_retract_resolution (σ := σ) (g := g) (N := N) D C hC
  obtain ⟨Φ, hΦ, hΦdeg⟩ := exists_diagonalEquiv σ g G (fun c x => by rw [hsmul, hσ])
    fun i j x => by rw [hsmul, hg, ite_mul, one_mul, zero_mul]
  let N₁ := TwistedTensor σ g C₁ N
  let G₁ : PolyGrading C n N₁ := grading σ g C₁ G
  let Gp : PolyGrading C n (Fin r → N₁) := G₁.shiftedPower fun j => (deg j : ℤ)
  let ι := piEquiv σ g N r
  let A : (Fin r → N₁) →ₗ[MvPolynomial (Fin n) C] (Fin r → N₁) :=
    ι.toLinearMap ∘ₗ map a ∘ₗ ι.symm.toLinearMap
  let E : (Fin r → N₁) →ₗ[MvPolynomial (Fin n) C] (Fin r → N₁) :=
    ι.toLinearMap ∘ₗ map e ∘ₗ ι.symm.toLinearMap
  let Ψ : (Fin r → N₁) →ₗ[MvPolynomial (Fin n) C] N :=
    Φ ∘ₗ map ψ ∘ₗ ι.symm.toLinearMap
  have hAapply : ∀ η, A η = ι (map a (ι.symm η)) := fun _ => rfl
  have hEapply : ∀ η, E η = ι (map e (ι.symm η)) := fun _ => rfl
  have hA : ∀ m, ∀ η ∈ Gp.piece m, A η ∈ Gp.piece (m - 1) := fun m η hη i => by
    rw [hAapply, piEquiv_map_symm_apply]
    refine sum_mem fun l _ => ?_
    rcases eq_or_ne (a (Pi.single l 1) i) 0 with h | h
    · rw [h, zero_smul, map_zero_apply]
      exact zero_mem _
    · have hd := congrArg (fun t : ℕ => (t : ℤ)) (hadeg i l h).2
      push_cast at hd
      rw [show m - 1 - (deg i : ℤ) = m - deg l by omega]
      exact map_mem G _ _ _ (hη l)
  have hE : ∀ m, ∀ η ∈ Gp.piece m, E η ∈ Gp.piece m := fun m η hη i => by
    rw [hEapply, piEquiv_map_symm_apply]
    refine sum_mem fun l _ => ?_
    rcases eq_or_ne (e (Pi.single l 1) i) 0 with h | h
    · rw [h, zero_smul, map_zero_apply]
      exact zero_mem _
    · show _ ∈ G₁.piece (m - (deg i : ℤ))
      rw [hedeg i l h]
      exact map_mem G _ _ _ (hη l)
  have hΨ : ∀ m, ∀ η ∈ Gp.piece m, Ψ η ∈ G.piece m := fun m η hη => by
    change Φ (map ψ (ι.symm η)) ∈ G.piece m
    rw [piEquiv_symm_apply, map_sum, map_sum]
    refine sum_mem fun l _ => ?_
    rw [map_comp_apply]
    rcases eq_or_ne (ψ (Pi.single l 1)) 0 with h | h
    · rw [show ψ ∘ₗ LinearMap.single C₁ (fun _ : Fin r => C₁) l = 0 from
        LinearMap.ext_ring (by simpa using h), map_zero_apply, map_zero]
      exact zero_mem _
    · refine hΦdeg _ _ (map_mem G _ _ _ ?_)
      have h' : η l ∈ G₁.piece (m - (deg l : ℤ)) := hη l
      rwa [hψdeg l h, Nat.cast_zero, sub_zero] at h'
  have hAA : ∀ η, A (A η) = 0 := fun η => by
    rw [hAapply, hAapply, ι.symm_apply_apply, map_comp_apply,
      show a ∘ₗ a = 0 from LinearMap.ext haa, map_zero_apply, map_zero]
  have hΨA : ∀ η, Ψ (A η) = 0 := fun η => by
    change Φ (map ψ (ι.symm (ι (map a (ι.symm η))))) = 0
    rw [ι.symm_apply_apply, map_comp_apply, show ψ ∘ₗ a = 0 from LinearMap.ext hψa, map_zero_apply,
      map_zero]
  have hAE : ∀ η, A (E η) = E (A η) := fun η => by
    simp only [hAapply, hEapply, LinearEquiv.symm_apply_apply, map_comp_apply]
    rw [show a ∘ₗ e = e ∘ₗ a from LinearMap.ext hae]
  have hEE : ∀ η, E (E η) = E η := fun η => by
    simp only [hEapply, LinearEquiv.symm_apply_apply, map_comp_apply]
    rw [show e ∘ₗ e = e from LinearMap.ext hee]
  have hV : Gp.IsHomogeneous (LinearMap.range E) :=
    (isHomogeneous_ker_range (G := Gp) (G' := Gp) E (d := 0) fun m η hη => by
      rw [add_zero]; exact hE m η hη).2
  have hVA : ∀ η ∈ LinearMap.range E, A η ∈ LinearMap.range E := by
    rintro _ ⟨η, rfl⟩
    exact ⟨A η, (hAE η).symm⟩
  have hfix : ∀ η : LinearMap.range E, map e (ι.symm η.1) = ι.symm η.1 := fun η => by
    obtain ⟨ξ, hξ⟩ := η.2
    rw [← hξ, hEapply, ι.symm_apply_apply, map_comp_apply,
      show e ∘ₗ e = e from LinearMap.ext hee]
  obtain ⟨f, hf, hfapply⟩ := hV.sub.exists_quasiIso_koszulDual_of_resolution
    (A.restrict hVA) (Ψ ∘ₗ (LinearMap.range E).subtype) (G' := G)
    (fun m η hη => hA m η.1 hη) (fun η => Subtype.ext (hAA η.1)) (fun m η hη => hΨ m η.1 hη)
    (fun η => hΨA η.1) k
    (fun z => by
      obtain ⟨w, rfl⟩ := hΦ.2 z
      obtain ⟨x, hx, hψx⟩ := hsurj w
      refine ⟨⟨ι x, ι x, ?_⟩, ?_⟩
      · rw [hEapply, ι.symm_apply_apply, hx]
      · change Φ (map ψ (ι.symm (ι x))) = Φ w
        rw [ι.symm_apply_apply, hψx])
    (fun η hη₁ hη₂ => by
      have h₁ : A η.1 = 0 := congrArg Subtype.val hη₁
      rw [hAapply, LinearEquiv.map_eq_zero_iff] at h₁
      obtain ⟨y, hy, hψy, hay⟩ :=
        hex _ (hfix η) h₁ (hΦ.1 ((show Φ _ = 0 from hη₂).trans (map_zero Φ).symm))
      refine ⟨⟨ι y, ι y, by rw [hEapply, ι.symm_apply_apply, hy]⟩, ?_, Subtype.ext ?_⟩
      · change Φ (map ψ (ι.symm (ι y))) = 0
        rw [ι.symm_apply_apply, hψy, map_zero]
      · change ι (map a (ι.symm (ι y))) = η.1
        rw [ι.symm_apply_apply, hay, ι.apply_symm_apply])
  let j := DGModule.restrictHom ρ (hV.sub.totalisedDualMap (hδ := fun m η hη => hA m η.1 hη)
    (hδδ := fun η => Subtype.ext (hAA η.1)) (G' := Gp) (δ' := A) (hδ' := hA) (hδδ' := hAA)
    (A.restrict hVA) k (LinearMap.range E).subtype (fun m η hη => hη) fun η => rfl)
  let fW := DGModule.restrictHom ρ (ExteriorAction.homOfLinearMap k
    (K := Gp.totalisedAction A hA hAA) (L := G.exteriorAction)
    ((Ψ.compLeft (Finset (Fin n))).restrictScalars C) (fun hx => compLeft_mem Gp Ψ hΨ hx)
    (fun η => map_totalisedD A Ψ hΨA η) fun v η => (compLeft_differential_vectorAction Ψ η v).2)
  have hjf : j ≫ fW = DGModule.restrictHom ρ f := DGModule.hom_ext fun η => (hfapply η).symm
  obtain ⟨u, hu⟩ := SemifreeModule.exists_comp_homClass_eq
    (DGModule.quasiIsomorphisms_restrictHom ρ hf) q
  have hc : c.toDGModule.IsCoherent := DGModule.IsCoherent.of_quasiIso q hq
    (G.isCoherent_restrictScalars_koszulDual ρ hρ)
  obtain ⟨b, hb⟩ := G.exists_piece_eq_bot
  refine SemifreeModule.prop_of_factors_through_union hR hfin hret
    (W := (Gp.totalisedDual A hA hAA k).restrictScalars ρ)
    (b := b + ((Finset.univ.sup deg : ℕ) : ℤ)) (fun m hm x hx => ?_) (fun Es => ?_) hc hq
    (u ≫ j) fW (by rw [Category.assoc, hjf, hu])
  · funext s i
    have hd : deg i ≤ Finset.univ.sup deg := Finset.le_sup (Finset.mem_univ i)
    obtain ⟨w, hw⟩ := hx s i
    have hlt : b < m + s.card - (deg i : ℤ) := by omega
    apply (toTensor σ g C₁ N).injective
    rw [← hw]
    refine Eq.trans (congrArg _ ?_) (map_zero _) |>.trans (map_zero _).symm
    clear hw
    induction w with
    | zero => rfl
    | add y z hy hz => rw [hy, hz, add_zero]
    | tmul t v =>
      rw [show v = 0 from Subtype.ext (hb _ hlt v.1 v.2), TensorProduct.tmul_zero]
  let coords : Fin r → Finset N₁ := fun i => Es.biUnion fun η =>
    Finset.univ.image fun s => (show Finset (Fin n) → Fin r → N₁ from η) s i
  obtain ⟨T, hT⟩ := exists_triangular_stages
    (S := fun T => ∃ hT : G₁.IsHomogeneous T, ∀ (a : ℤ) (L : SemifreeModule R.obj)
      (π : L.toDGModule ⟶ ((hT.sub.shift a).koszulDual k).restrictScalars ρ),
      quasiIsomorphisms R.obj π → Q L)
    (fun X => by
      obtain ⟨T, hT, hX, hfg, hQT⟩ := hstage X
      exact ⟨T, hX, ⟨hT, hQT⟩, hfg⟩) r
    (fun i l => map ((a (Pi.single l 1) i) • LinearMap.id)) coords
  let W : ℕ → Submodule (MvPolynomial (Fin n) C) (Fin r → N₁) := fun i =>
    ⨅ l : Fin r, (if (l : ℕ) < i then T l else ⊥).comap (LinearMap.proj l)
  have hmemW : ∀ i (η : Fin r → N₁), η ∈ W i ↔
      ∀ l : Fin r, η l ∈ (if (l : ℕ) < i then T l else ⊥) := fun i η => by
    simp only [W, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.proj_apply]
  have hproj : ∀ (l : Fin r) m (η : Fin r → N₁),
      G₁.component (m - deg l) (η l) = Gp.component m η l := fun l m η =>
    component_map (G := Gp) (G' := G₁) (d := -(deg l : ℤ))
      (LinearMap.proj l : (Fin r → N₁) →ₗ[MvPolynomial (Fin n) C] N₁) (fun _ _ h => h l) m η
  have hW : ∀ i, Gp.IsHomogeneous (W i) := fun i η hη m => (hmemW _ _).2 fun l => by
    have h := (hmemW _ _).1 hη l
    rw [← hproj]
    split_ifs at h ⊢
    · exact (hT l).1.1 _ h _
    · rw [(Submodule.mem_bot _).1 h, map_zero]
      exact zero_mem _
  have hmono : Monotone W := fun i i' hii η hη => (hmemW _ _).2 fun l => by
    have h := (hmemW _ _).1 hη l
    by_cases h₁ : (l : ℕ) < i
    · rw [if_pos h₁] at h
      rwa [if_pos (by omega : (l : ℕ) < i')]
    · rw [if_neg h₁, Submodule.mem_bot] at h
      rw [h]
      exact zero_mem _
  have hWA : ∀ i, ∀ η ∈ W (i + 1), A η ∈ W i := fun i η hη => (hmemW _ _).2 fun l => by
    rw [hAapply, piEquiv_map_symm_apply]
    refine sum_mem fun l' _ => ?_
    rcases eq_or_ne (a (Pi.single l' 1) l) 0 with h | h
    · rw [h, zero_smul, map_zero_apply]
      exact zero_mem _
    · have hlt := (hadeg l l' h).1
      have h' := (hmemW _ _).1 hη l'
      by_cases h'' : (l' : ℕ) < i + 1
      · rw [if_pos h''] at h'
        rw [if_pos (by omega : (l : ℕ) < i)]
        exact (hT l').2.2.2 l hlt _ h'
      · rw [if_neg h''] at h'
        rw [(Submodule.mem_bot _).1 h', map_zero]
        exact zero_mem _
  refine ⟨((hW r).sub.totalisedDual (restrictEnd A (W r) (mapsTo_filtration A hWA hmono r))
      (fun m v hv => hA m v.1 hv) (fun v => Subtype.ext (hAA v.1)) k).restrictScalars ρ,
    DGModule.restrictHom ρ ((hW r).sub.totalisedDualMap
      (hδ := fun m v hv => hA m v.1 hv) (hδδ := fun v => Subtype.ext (hAA v.1)) (G' := Gp)
      (δ' := A) (hδ' := hA) (hδδ' := hAA)
      (restrictEnd A (W r) (mapsTo_filtration A hWA hmono r)) k (W r).subtype (fun m v hv => hv)
      fun v => rfl),
    fun x y h => funext fun s => Subtype.ext (congrFun h s), fun m x hx hxm => ?_, fun L π hπ => ?_⟩
  · have hxW : ∀ s, (show Finset (Fin n) → Fin r → N₁ from x) s ∈ W r := fun s =>
      (hmemW _ _).2 fun l => by
        rw [if_pos l.2]
        exact (hT l).2.1 (Finset.mem_biUnion.2
          ⟨x, hx, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩)
    exact ⟨fun s => ⟨_, hxW s⟩, fun s => hxm s, rfl⟩
  refine Gp.prop_totalisedDual_of_filtration A hA hAA ρ hW hWA hmono hQ
    ((Submodule.eq_bot_iff _).2 fun η hη => funext fun l => by
      simpa using (hmemW 0 η).1 hη l) r (fun i hi hP P p hp => ?_) π hπ
  let θ₀ : W (i + 1) →ₗ[MvPolynomial (Fin n) C] T ⟨i, hi⟩ :=
    LinearMap.codRestrict _ (LinearMap.proj ⟨i, hi⟩ ∘ₗ (W (i + 1)).subtype) fun η => by
      have h := (hmemW _ _).1 η.2 ⟨i, hi⟩
      rwa [if_pos (Nat.lt_succ_self i)] at h
  have hθ₀ : (W i).comap (W (i + 1)).subtype = LinearMap.ker θ₀ := by
    ext η
    rw [Submodule.mem_comap, LinearMap.mem_ker, hmemW]
    refine ⟨fun h => Subtype.ext ?_, fun h l => ?_⟩
    · show η.1 ⟨i, hi⟩ = 0
      simpa using h ⟨i, hi⟩
    have hl := (hmemW _ _).1 η.2 l
    by_cases h₁ : (l : ℕ) < i
    · rw [if_pos h₁]
      rwa [if_pos (by omega)] at hl
    · rw [if_neg h₁, Submodule.mem_bot]
      rcases eq_or_ne (l : ℕ) i with e | e
      · exact (Fin.ext e : l = ⟨i, hi⟩) ▸ congrArg Subtype.val h
      · rwa [if_neg (by omega), Submodule.mem_bot] at hl
  let θ := ((W i).comap (W (i + 1)).subtype).liftQ θ₀ hθ₀.le
  have hθinj : Function.Injective θ :=
    LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ hθ₀)
  have hθsurj : Function.Surjective θ := fun t => by
    refine ⟨Submodule.Quotient.mk ⟨Pi.single ⟨i, hi⟩ t.1, (hmemW _ _).2 fun l => ?_⟩,
      Subtype.ext ?_⟩
    · rcases eq_or_ne l ⟨i, hi⟩ with rfl | e
      · rw [if_pos (Nat.lt_succ_self i), Pi.single_eq_same]
        exact t.2
      · rw [Pi.single_eq_of_ne e]
        exact zero_mem _
    · exact Pi.single_eq_same (M := fun _ => N₁) _ t.1
  have hθ : ∀ m, ∀ v ∈ hP.quotient.piece m,
      θ v ∈ ((hT ⟨i, hi⟩).1.1.sub.shift (deg ⟨i, hi⟩ : ℤ)).piece m := by
    rintro m _ ⟨η, hη, rfl⟩
    exact hη ⟨i, hi⟩
  refine (hT ⟨i, hi⟩).1.2 _ P (p ≫ DGModule.restrictHom ρ (koszulDualMap k θ hθ))
    ((quasiIsomorphisms R.obj).comp_mem _ _ hp (DGModule.quasiIsomorphisms_of_bijective
      ⟨injective_koszulDualMap k hθ hθinj, fun y =>
        ⟨fun s => (hθsurj (y s)).choose, funext fun s => (hθsurj (y s)).choose_spec⟩⟩
      fun d y hy => exists_koszulDualMap_eq k hθ hy fun s => hθsurj _))

end DerivedGeometry.SupportConditions
