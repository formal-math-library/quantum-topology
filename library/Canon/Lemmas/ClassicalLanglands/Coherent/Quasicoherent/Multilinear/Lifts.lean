import Canon.DerivedGeometry.QuasiCoherentComplexes
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Multilinear.Blocks
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Composites of universal multilinear maps and coCartesian morphisms of tuples

A multilinear map in several blocks of variables factors uniquely through universal maps in the
blocks, also as a map of complexes: the Leibniz rule follows from uniqueness.  So composites of
universal maps are universal and a morphism of tuples of K-flat complexes with universal
components is strongly coCartesian over its scheme and pointed set.

## Main results

* `Scheme.ComplexMultilinearMap.existsUnique_comp`, `Scheme.ComplexMultilinearMap.isUniversal_comp`.
* `Scheme.KFlatTuple.isStronglyCocartesian_of_isUniversal`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme

open Modules

variable {X Y Z : Scheme.{u}} {f : Y ⟶ X} {g : Z ⟶ Y}

namespace DegreeMultilinearMap

variable {ι : Type} [Fintype ι] [LinearOrder ι] {K : ι → CochainComplex X.Modules ℤ} {n : ℤ}

/-- A family over a composite as a family with values in a direct image. -/
def toPushforward {G : Z.Modules} (φ : DegreeMultilinearMap (g ≫ f) K G n) :
    DegreeMultilinearMap f K ((Modules.pushforward g).obj G) n where
  app U x := φ.app U x
  app_eq_zero := φ.app_eq_zero
  map_add := φ.map_add
  map_smul U x a m r v := φ.map_smul U x a m r v
  naturality h x := φ.naturality h x

/-- A family with values in a direct image as a family over a morphism. -/
def ofPushforward {κ : Type} [Fintype κ] [LinearOrder κ] {M : κ → CochainComplex Y.Modules ℤ}
    {G : Z.Modules} (ψ : DegreeMultilinearMap (𝟙 Y) M ((Modules.pushforward g).obj G) n) :
    DegreeMultilinearMap g M G n where
  app V y := ψ.app V y
  app_eq_zero := ψ.app_eq_zero
  map_add := ψ.map_add
  map_smul V y a m r v := by
    refine (ψ.map_smul V y a m r v).trans ?_
    exact congrArg (fun c : Γ(Y, V) => g.app V c • (show Γ(G, g ⁻¹ᵁ V) from
      ψ.app V (Function.update y a ⟨m, v⟩))) (ConcreteCategory.congr_hom (Scheme.Hom.id_app V) r)
  naturality h y := ψ.naturality h y

/-- A family in one degree of a multilinear map of complexes. -/
def ofMap {N : CochainComplex Y.Modules ℤ} (v : ComplexMultilinearMap f K N) (n : ℤ) :
    DegreeMultilinearMap f K (N.X n) n :=
  v.degreeMap (𝟙 (N.X n))

@[simp]
theorem ofMap_app {N : CochainComplex Y.Modules ℤ} (v : ComplexMultilinearMap f K N) (n : ℤ)
    (U : X.Opens) (x : ∀ a, GradedSection (K a) U) : (ofMap v n).app U x = v.app U x n :=
  rfl

/-- The multiple of a family by a sign that depends on the degrees alone. -/
def signed (ε : (ι → ℤ) → ℤ) {G : Y.Modules} (φ : DegreeMultilinearMap f K G n) :
    DegreeMultilinearMap f K G n where
  app U x := (ε fun a => (x a).1).negOnePow • φ.app U x
  app_eq_zero U x h := by rw [φ.app_eq_zero U x h, smul_zero]
  map_add U x a m v w := by
    have e : ∀ t : Γ((K a).X m, U),
        (fun b => (Function.update x a (⟨m, t⟩ : GradedSection (K a) U) b).1) =
          Function.update (fun b => (x b).1) a m := fun t => funext fun b =>
      Function.apply_update (fun k (s : GradedSection (K k) U) => s.1) x a ⟨m, t⟩ b
    rw [φ.map_add, e, e, e, smul_add]
  map_smul U x a m r v := by
    have e : ∀ t : Γ((K a).X m, U),
        (fun b => (Function.update x a (⟨m, t⟩ : GradedSection (K a) U) b).1) =
          Function.update (fun b => (x b).1) a m := fun t => funext fun b =>
      Function.apply_update (fun k (s : GradedSection (K k) U) => s.1) x a ⟨m, t⟩ b
    rw [φ.map_smul, e, e]
    exact smul_comm _ _ _
  naturality {U V} h x := by
    rw [← φ.naturality h x, Units.smul_def, Units.smul_def]
    exact map_zsmul (G.presheaf.map (homOfLE (f.preimage_mono h)).op).hom _ _

variable {G : Y.Modules}

/-- The value as a function of one of the variables. -/
def applyAt (φ : DegreeMultilinearMap f K G n) (U : X.Opens) (x : ∀ a, GradedSection (K a) U)
    (a : ι) (m : ℤ) : Γ((K a).X m, U) →+ Γ(G, f ⁻¹ᵁ U) :=
  AddMonoidHom.mk' (fun v => φ.app U (Function.update x a ⟨m, v⟩))
    fun v w => φ.map_add U x a m v w

theorem applyAt_apply (φ : DegreeMultilinearMap f K G n) (U : X.Opens)
    (x : ∀ a, GradedSection (K a) U) (a : ι) (m : ℤ) (v : Γ((K a).X m, U)) :
    φ.applyAt U x a m v = φ.app U (Function.update x a ⟨m, v⟩) :=
  rfl

theorem differential_restrict {A : CochainComplex X.Modules ℤ} {U V : X.Opens} (h : U ≤ V)
    (t : GradedSection A V) :
    t.differential.restrict (homOfLE h) = (t.restrict (homOfLE h)).differential :=
  Sigma.ext rfl (heq_of_eq (res_app (A.d t.1 (t.1 + 1)) h t.2))

/-- The alternating sum of the values on the differentials of the variables. -/
def differentialSum (φ : DegreeMultilinearMap f K G (n + 1)) : DegreeMultilinearMap f K G n where
  app U x := ∑ a, (∑ b ∈ Finset.univ.filter (· < a), (x b).1).negOnePow •
    φ.app U (Function.update x a (x a).differential)
  app_eq_zero U x h := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [φ.app_eq_zero, smul_zero]
    intro h'
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self,
      Finset.sum_congr rfl fun b hb => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]] at h'
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h
    simp only [GradedSection.differential] at h'
    omega
  map_add U x a m v w := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hd : ∀ t : Γ((K a).X m, U),
        (∑ b ∈ Finset.univ.filter (· < c),
          (Function.update x a (⟨m, t⟩ : GradedSection (K a) U) b).1) =
        ∑ b ∈ Finset.univ.filter (· < c), Function.update (fun b => (x b).1) a m b := fun t =>
      Finset.sum_congr rfl fun b _ =>
        Function.apply_update (fun k (s : GradedSection (K k) U) => s.1) x a ⟨m, t⟩ b
    rw [hd, hd, hd, ← smul_add]
    congr 1
    rcases eq_or_ne c a with rfl | hc
    · have hs : ∀ t : Γ((K c).X m, U),
          (Function.update x c (⟨m, t⟩ : GradedSection (K c) U) c).differential =
            ⟨m + 1, ((K c).d m (m + 1)).app U t⟩ := fun t => by rw [Function.update_self]; rfl
      simp only [hs, Function.update_idem, _root_.map_add]
      exact φ.map_add U x c (m + 1) _ _
    · simp only [Function.update_of_ne hc, Function.update_comm hc.symm]
      exact φ.map_add U _ a m v w
  map_smul U x a m r v := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hd : ∀ t : Γ((K a).X m, U),
        (∑ b ∈ Finset.univ.filter (· < c),
          (Function.update x a (⟨m, t⟩ : GradedSection (K a) U) b).1) =
        ∑ b ∈ Finset.univ.filter (· < c), Function.update (fun b => (x b).1) a m b := fun t =>
      Finset.sum_congr rfl fun b _ =>
        Function.apply_update (fun k (s : GradedSection (K k) U) => s.1) x a ⟨m, t⟩ b
    rw [hd, hd, smul_comm (f.app U r)]
    congr 1
    rcases eq_or_ne c a with rfl | hc
    · have hs : ∀ t : Γ((K c).X m, U),
          (Function.update x c (⟨m, t⟩ : GradedSection (K c) U) c).differential =
            ⟨m + 1, ((K c).d m (m + 1)).app U t⟩ := fun t => by rw [Function.update_self]; rfl
      simp only [hs, Function.update_idem, Hom.app_smul]
      exact φ.map_smul U x c (m + 1) r _
    · simp only [Function.update_of_ne hc, Function.update_comm hc.symm]
      exact φ.map_smul U _ a m r v
  naturality {U V} h x := by
    refine (map_sum (G.presheaf.map (homOfLE (f.preimage_mono h)).op).hom _ _).trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Units.smul_def, Units.smul_def]
    refine (map_zsmul (G.presheaf.map (homOfLE (f.preimage_mono h)).op).hom _ _).trans
      (congrArg (_ • ·) ((φ.naturality h _).trans (congrArg (φ.app U) (funext fun b => ?_))))
    rcases eq_or_ne b a with rfl | hb
    · rw [Function.update_self, Function.update_self, differential_restrict]
    · rw [Function.update_of_ne hb, Function.update_of_ne hb]

end DegreeMultilinearMap

namespace ComplexMultilinearMap

variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
  {σ : κ → Type} [∀ j, Fintype (σ j)] [∀ j, LinearOrder (σ j)]
  {K : ι → CochainComplex X.Modules ℤ} {M : κ → CochainComplex Y.Modules ℤ}
  {e : (Σ j, σ j) ≃ ι} {u : ∀ j, ComplexMultilinearMap f (fun a : σ j => K (e ⟨j, a⟩)) (M j)}

omit [Fintype κ] in
/-- The exponent of the sign of the blocks. -/
abbrev blockExponent (e : (Σ j, σ j) ≃ ι) (d : ι → ℤ) : ℤ :=
  koszulExponent (fun i => (e.symm i).1) d

/-- The alternating sum of a family on the values of the inner maps, differentiated. -/
theorem differentialSum_innerValues (he : ∀ j, StrictMono fun a => e ⟨j, a⟩) {G : Y.Modules}
    {n : ℤ} (ψ : DegreeMultilinearMap (𝟙 Y) M G (n + 1)) (U : X.Opens)
    (x : ∀ i, GradedSection (K i) U) :
    (blockExponent e fun i => (x i).1).negOnePow •
        ψ.differentialSum.app (f ⁻¹ᵁ U) (innerValues e u U x) =
      ∑ i, (∑ b ∈ Finset.univ.filter (· < i), (x b).1).negOnePow •
        ((blockExponent e fun b => (Function.update x i (x i).differential b).1).negOnePow •
          ψ.app (f ⁻¹ᵁ U) (innerValues e u U (Function.update x i (x i).differential))) := by
  refine (Finset.smul_sum).trans ?_
  rw [← Equiv.sum_comp e, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hy : (innerValues e u U x j).differential =
      ⟨(∑ a, (x (e ⟨j, a⟩)).1) + 1,
        ∑ a, (∑ b ∈ Finset.univ.filter (· < a), (x (e ⟨j, b⟩)).1).negOnePow •
          (u j).app U (Function.update (fun a' => x (e ⟨j, a'⟩)) a (x (e ⟨j, a⟩)).differential)
            ((∑ a, (x (e ⟨j, a⟩)).1) + 1)⟩ :=
    Sigma.ext rfl (heq_of_eq ((u j).leibniz U _ _))
  rw [hy, ← DegreeMultilinearMap.applyAt_apply, map_sum]
  simp only [Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [innerValues_update]
  have ho : (u j).out U
      (Function.update (fun a' => x (e ⟨j, a'⟩)) a (x (e ⟨j, a⟩)).differential) =
      ⟨(∑ a, (x (e ⟨j, a⟩)).1) + 1, (u j).app U
        (Function.update (fun a' => x (e ⟨j, a'⟩)) a (x (e ⟨j, a⟩)).differential)
          ((∑ a, (x (e ⟨j, a⟩)).1) + 1)⟩ := out_eq _ _ _ <| by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self,
      ← Finset.add_sum_erase _ (fun a => (x (e ⟨j, a⟩)).1) (Finset.mem_univ a),
      Finset.sum_congr rfl fun b hb => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]]
    simp only [GradedSection.differential]
    ring
  rw [ho, Units.smul_def (m := (Int.negOnePow _ : ℤˣ)), map_zsmul, ← Units.smul_def,
    DegreeMultilinearMap.applyAt_apply, smul_smul]
  congr 1
  simp only [← Int.negOnePow_add, add_assoc]
  have hd : (fun i => (Function.update x (e ⟨j, a⟩) (x (e ⟨j, a⟩)).differential i).1) =
      Function.update (fun i => (x i).1) (e ⟨j, a⟩) ((x (e ⟨j, a⟩)).1 + 1) :=
    funext fun i => by
      by_cases h : i = e ⟨j, a⟩
      · subst h; simp [GradedSection.differential]
      · simp [h]
  rw [hd]
  refine Eq.trans ?_ (koszulExponent_update_negOnePow _ (fun i => (x i).1) (e ⟨j, a⟩))
  congr 1
  congr 1
  congr 1
  · simp only [← Equiv.sum_comp e, Fintype.sum_sigma, innerValues, out, Finset.sum_filter,
      Equiv.symm_apply_apply]
    refine Finset.sum_congr rfl fun j' _ => ?_
    split_ifs <;> simp
  · simp only [← Equiv.sum_comp e, Fintype.sum_sigma, Finset.sum_filter,
      Equiv.symm_apply_apply, ite_and]
    rw [Finset.sum_eq_single j (fun j' _ h => by simp [h]) (by simp)]
    simp [(he j).lt_iff_lt]

variable (hu : ∀ j, (u j).IsUniversal)
include hu

/-- Multilinear maps factor uniquely through universal maps in blocks of the variables. -/
theorem existsUnique_comp (he : ∀ j, StrictMono fun a => e ⟨j, a⟩)
    {N : CochainComplex Z.Modules ℤ} (v : ComplexMultilinearMap (g ≫ f) K N) :
    ∃! ψ : ComplexMultilinearMap g M N, comp e he u ψ = v := by
  choose ψ hψ huniq using fun n =>
    existsUnique_factor hu ((DegreeMultilinearMap.ofMap v n).toPushforward.signed (blockExponent e))
  have hsq : ∀ {A : Type u} [AddCommGroup A] (z : ℤ) (t : A),
      z.negOnePow • (z.negOnePow • t) = t := fun z t => by
    rw [smul_smul, Int.units_mul_self, one_smul]
  have hval : ∀ n U x, (blockExponent e fun i => (x i).1).negOnePow •
      (ψ n).app (f ⁻¹ᵁ U) (innerValues e u U x) = v.app U x n := fun n U x =>
    (congrArg ((blockExponent e fun i => (x i).1).negOnePow • ·) (hψ n U x)).trans
      (hsq (A := Γ(N.X n, g ⁻¹ᵁ (f ⁻¹ᵁ U))) _ _)
  let χ : ComplexMultilinearMap g M N :=
    { app := fun V y n => (DegreeMultilinearMap.ofPushforward (ψ n)).app V y
      app_eq_zero := fun V y n h => (DegreeMultilinearMap.ofPushforward (ψ n)).app_eq_zero V y h
      map_add := fun V y a m t w n =>
        (DegreeMultilinearMap.ofPushforward (ψ n)).map_add V y a m t w
      map_smul := fun V y a m r t n =>
        (DegreeMultilinearMap.ofPushforward (ψ n)).map_smul V y a m r t
      naturality := fun i y n => (DegreeMultilinearMap.ofPushforward (ψ n)).naturality i.le y
      leibniz := fun V y n => by
        let d := (Modules.pushforward g).map (N.d n (n + 1))
        let L : DegreeMultilinearMap (𝟙 Y) M ((Modules.pushforward g).obj (N.X (n + 1))) n :=
          { app := fun V y => d.app V ((ψ n).app V y)
            app_eq_zero := fun V y h => by rw [(ψ n).app_eq_zero V y h]; exact map_zero _
            map_add := fun V y a m t w => by rw [(ψ n).map_add V y a m t w]; exact _root_.map_add _ _ _
            map_smul := fun V y a m r t => by
              rw [(ψ n).map_smul V y a m r t]; exact Hom.app_smul d _ _
            naturality := fun h y => (res_app d _ _).trans (congrArg _ ((ψ n).naturality h y)) }
        suffices L = (ψ (n + 1)).differentialSum from
          congrArg (fun F : DegreeMultilinearMap (𝟙 Y) M
            ((Modules.pushforward g).obj (N.X (n + 1))) n => F.app V y) this
        let φ : DegreeMultilinearMap f K ((Modules.pushforward g).obj (N.X (n + 1))) n :=
          ((DegreeMultilinearMap.ofMap v (n + 1)).differentialSum.toPushforward).signed
            (blockExponent e)
        have h₁ : ∀ U x, L.app (f ⁻¹ᵁ U) (innerValues e u U x) = φ.app U x := fun U x => by
          change d.app _ _ = _
          refine (congrArg _ (hψ n U x)).trans ?_
          exact (map_zsmul ((N.d n (n + 1)).app (g ⁻¹ᵁ (f ⁻¹ᵁ U))).hom _ (v.app U x n)).trans
            (congrArg (_ • ·) (v.leibniz U x n))
        have h₂ : ∀ U x,
            (ψ (n + 1)).differentialSum.app (f ⁻¹ᵁ U) (innerValues e u U x) = φ.app U x := by
          intro U x
          have h := (differentialSum_innerValues (u := u) he (ψ (n + 1)) U x).trans
            (Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (hval (n + 1) U _))
          exact (hsq (A := Γ(N.X (n + 1), g ⁻¹ᵁ (f ⁻¹ᵁ U))) _ _).symm.trans
            (congrArg ((blockExponent e fun i => (x i).1).negOnePow • ·) h)
        exact (existsUnique_factor hu φ).unique h₁ h₂ }
  refine ⟨χ, ComplexMultilinearMap.ext (funext fun U => funext fun x => funext fun n => hval n U x),
    fun χ' hχ' => ?_⟩
  refine ComplexMultilinearMap.ext (funext fun V => funext fun y => funext fun n => ?_)
  let ψ' : DegreeMultilinearMap (𝟙 Y) M ((Modules.pushforward g).obj (N.X n)) n :=
    { app := fun V y => χ'.app V y n
      app_eq_zero := fun V y h => χ'.app_eq_zero V y n h
      map_add := fun V y a m t w => χ'.map_add V y a m t w n
      map_smul := fun V y a m r t => (χ'.map_smul V y a m r t n).trans
        (congrArg (fun c : Γ(Y, V) => g.app V c • χ'.app V _ n)
          (ConcreteCategory.congr_hom (Scheme.Hom.id_app V) r).symm)
      naturality := fun h y => χ'.naturality (homOfLE h) y n }
  have h' := huniq n ψ' fun U x => by
    have h := congrArg (fun w : ComplexMultilinearMap (g ≫ f) K N => w.app U x n) hχ'
    exact (hsq (A := Γ(N.X n, g ⁻¹ᵁ (f ⁻¹ᵁ U))) _ _).symm.trans
      (congrArg ((blockExponent e fun i => (x i).1).negOnePow • ·) h)
  exact congrArg (fun F : DegreeMultilinearMap (𝟙 Y) M _ n => F.app V y) h'

/-- A composite of universal maps is universal. -/
theorem isUniversal_comp (he : ∀ j, StrictMono fun a => e ⟨j, a⟩)
    {N : CochainComplex Z.Modules ℤ} {v : ComplexMultilinearMap g M N} (hv : v.IsUniversal) :
    (comp e he u v).IsUniversal := by
  intro n G φ
  obtain ⟨ψ, hψ, huniq⟩ := existsUnique_factor hu (φ.toPushforward.signed (blockExponent e))
  obtain ⟨H, hH, hHuniq⟩ := hv n G (DegreeMultilinearMap.ofPushforward ψ)
  have hsq : ∀ {A : Type u} [AddCommGroup A] (z : ℤ) (t : A),
      z.negOnePow • (z.negOnePow • t) = t := fun z t => by
    rw [smul_smul, Int.units_mul_self, one_smul]
  have happ : ∀ (H' : N.X n ⟶ G) U x, H'.app ((g ≫ f) ⁻¹ᵁ U) ((comp e he u v).app U x n) =
      (blockExponent e fun i => (x i).1).negOnePow •
        H'.app (g ⁻¹ᵁ (f ⁻¹ᵁ U)) (v.app (f ⁻¹ᵁ U) (innerValues e u U x) n) := fun H' U x => by
    change H'.app (g ⁻¹ᵁ (f ⁻¹ᵁ U)) (_ • _) = _
    rw [Units.smul_def, map_zsmul]
    rfl
  refine ⟨H, fun U x => ?_, fun H' hH' => hHuniq H' fun V y => ?_⟩
  · rw [happ, hH]
    exact (congrArg ((blockExponent e fun i => (x i).1).negOnePow • ·) (hψ U x)).trans
      (hsq (A := Γ(G, g ⁻¹ᵁ (f ⁻¹ᵁ U))) _ _)
  · let ψ' : DegreeMultilinearMap (𝟙 Y) M ((Modules.pushforward g).obj G) n :=
      { app := fun V y => H'.app (g ⁻¹ᵁ V) (v.app V y n)
        app_eq_zero := fun V y h => (v.degreeMap H').app_eq_zero V y h
        map_add := fun V y a m t w => (v.degreeMap H').map_add V y a m t w
        map_smul := fun V y a m r t => ((v.degreeMap H').map_smul V y a m r t).trans
          (congrArg (fun c : Γ(Y, V) => g.app V c • H'.app (g ⁻¹ᵁ V) _)
            (ConcreteCategory.congr_hom (Scheme.Hom.id_app V) r).symm)
        naturality := fun h y => (v.degreeMap H').naturality h y }
    have h' := huniq ψ' fun U x => by
      refine (hsq (A := Γ(G, g ⁻¹ᵁ (f ⁻¹ᵁ U))) _ _).symm.trans
        (congrArg ((blockExponent e fun i => (x i).1).negOnePow • ·) ?_)
      exact (happ H' U x).symm.trans (hH' U x)
    exact congrArg (fun F : DegreeMultilinearMap (𝟙 Y) M _ n => F.app V y) h'

end ComplexMultilinearMap

namespace KFlatTuple

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)}

/-- A morphism of tuples with universal components is strongly coCartesian. -/
theorem isStronglyCocartesian_of_isUniversal {A B : KFlatTuple P} (φ : A ⟶ B)
    (hφ : ∀ j, (φ.map j).IsUniversal) :
    (proj.{u} (P := P)).IsStronglyCocartesian ((proj.{u} (P := P)).map φ) φ where
  universal_property' {C} h ψ hψ := by
    have hf := IsHomLift.eq_of_isHomLift (proj.{u} (P := P))
      ((proj.{u} (P := P)).map φ ≫ h) ψ
    obtain ⟨b, i, m⟩ := ψ
    obtain rfl : b = h.1.unop.hom ≫ φ.base :=
      (congrArg (fun t : _ × _ => t.1.unop.hom) hf).symm
    let β : Fin B.arity → Option (Fin C.arity) := h.2
    obtain rfl : i = fun a => (φ.index a).bind β := (congrArg Prod.snd hf).symm
    choose χ hχ huniq using fun k : Fin C.arity =>
      ComplexMultilinearMap.existsUnique_comp
        (K := fun a : {a : Fin A.arity // (φ.index a).bind β = some k} => (A.complex a.1).obj)
        (e := fiberEquiv φ.index β k) (u := fun j => φ.map j.1) (fun j => hφ j.1)
        (fun _ _ _ h => h) (m k)
    refine ⟨⟨h.1.unop.hom, β, χ⟩, ⟨?_, ?_⟩, ?_⟩
    · exact IsHomLift.map (proj.{u} (P := P)) (⟨h.1.unop.hom, β, χ⟩ : B ⟶ C)
    · exact congrArg (Hom.mk (h.1.unop.hom ≫ φ.base) fun a => (φ.index a).bind β) (funext hχ)
    · rintro ⟨b', i', χ'⟩ ⟨hl, heq⟩
      have hf' := IsHomLift.eq_of_isHomLift (proj.{u} (P := P)) h (⟨b', i', χ'⟩ : B ⟶ C)
      obtain rfl : b' = h.1.unop.hom := (congrArg (fun t : _ × _ => t.1.unop.hom) hf').symm
      obtain rfl : i' = β := (congrArg Prod.snd hf').symm
      congr 1
      funext k
      refine huniq k (χ' k) ?_
      exact congrFun (eq_of_heq (Hom.mk.inj heq).2.2) k

end KFlatTuple

end AlgebraicGeometry.Scheme
