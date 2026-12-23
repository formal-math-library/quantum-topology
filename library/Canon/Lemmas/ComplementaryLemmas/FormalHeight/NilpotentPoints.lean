import Canon.Lemmas.ComplementaryLemmas.FormalHeight.NilpotentValues
import Canon.RingTheory.FormalGroup.Groupoid
import Canon.RingTheory.FormalGroup.OneDimensional

/-!
# A formal group law is determined by its nilpotent points

The nilpotent elements of an algebra are a group for every formal group law.  A map of these groups
that is natural in the algebra is given by a power series: its value at the class of `X` in the
truncated power series rings.

## Main results

* `ComplementaryLemmas.exists_hom`: natural maps are homomorphisms of formal group laws.
* `ComplementaryLemmas.nonempty_iso`: formal group laws with isomorphic points are isomorphic.
-/

universe u

open CategoryTheory MvPowerSeries

noncomputable section

namespace ComplementaryLemmas

variable {A : Type u} [CommRing A] {F G H : FormalGroup A}

/-- The power series given by a natural map of nilpotent points. -/
theorem exists_series (η : F.nilpotentPointFunctor ⟶ G.nilpotentPointFunctor) :
    ∃ f : PowerSeries A, ∀ (B : CommAlgCat.{u} A) (b : F.NilpotentPoint B),
      ((η.app B).hom b).1 = nilpotentEval A (fun _ : Unit => b.1) (fun _ => b.2) f := by
  let I (n : ℕ) : Ideal (PowerSeries A) := Ideal.span {PowerSeries.X ^ n}
  let Q (n : ℕ) : CommAlgCat.{u} A := .of A (PowerSeries A ⧸ I n)
  let x (n : ℕ) : F.NilpotentPoint (Q n) := ⟨Ideal.Quotient.mk (I n) PowerSeries.X, n,
    (map_pow _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))⟩
  have hr (n : ℕ) : ∃ r, Ideal.Quotient.mk (I n) r = ((η.app (Q n)).hom (x n)).1 :=
    Ideal.Quotient.mk_surjective _
  choose r hr using hr
  have hη {B C : CommAlgCat.{u} A} (φ : B ⟶ C) (b : F.NilpotentPoint B) (c : F.NilpotentPoint C)
      (h : φ.hom b.1 = c.1) : ((η.app C).hom c).1 = φ.hom ((η.app B).hom b).1 := by
    have h1 := ConcreteCategory.congr_hom (η.naturality φ) b
    obtain rfl : F.nilpotentPointFunctor.map φ b = c := Subtype.ext h
    exact congrArg Subtype.val h1
  have hmn {m n : ℕ} (h : m ≤ n) {k : ℕ} (hk : k < m) :
      PowerSeries.coeff k (r m) = PowerSeries.coeff k (r n) := by
    have hI : I n ≤ I m := Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h)
    have h1 := (hr m).trans (hη (CommAlgCat.ofHom (Ideal.Quotient.factorₐ A hI)) (x n) (x m) rfl)
    rw [← hr n] at h1
    have h2 := PowerSeries.X_pow_dvd_iff.1
      (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h1)) k hk
    rwa [map_sub, sub_eq_zero] at h2
  let f : PowerSeries A := .mk fun k => PowerSeries.coeff k (r (k + 1))
  have hf (n : ℕ) : Ideal.Quotient.mk (I n) f = Ideal.Quotient.mk (I n) (r n) := by
    refine Ideal.Quotient.eq.2
      (Ideal.mem_span_singleton.2 (PowerSeries.X_pow_dvd_iff.2 fun k hk => ?_))
    rw [map_sub, PowerSeries.coeff_mk, hmn hk k.lt_succ_self, sub_self]
  refine ⟨f, fun B b => ?_⟩
  obtain ⟨n, hn⟩ := b.2
  let ε := nilpotentEval A (fun _ : Unit => b.1) (fun _ => b.2)
  have hε (p : PowerSeries A) (hp : p ∈ I n) : ε p = 0 := by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hp
    rw [map_mul, map_pow]
    exact mul_eq_zero_of_left ((congrArg (· ^ n) (nilpotentEval_X _ _ ())).trans hn) _
  exact (hη (B := Q n) (C := B) (CommAlgCat.ofHom (Ideal.Quotient.liftₐ (I n) ε hε)) (x n) b
    (nilpotentEval_X (fun _ : Unit => b.1) (fun _ => b.2) ())).trans
      (congrArg (Ideal.Quotient.liftₐ (I n) ε hε)
      ((hr n).symm.trans (hf n).symm))

/-- Power series in one variable with the same values at all nilpotent elements are equal. -/
theorem powerSeries_ext {f g : PowerSeries A} (h : ∀ (B : CommAlgCat.{u} A) (b : B)
    (hb : IsNilpotent b), nilpotentEval A (fun _ : Unit => b) (fun _ => hb) f =
      nilpotentEval A (fun _ : Unit => b) (fun _ => hb) g) : f = g :=
  eq_of_nilpotentEval fun _ hb => h (.of A _) _ (hb ())

/-- The sum of two nilpotent points is the value of the formal group law. -/
theorem val_add (F : FormalGroup A) {B : Type u} [CommRing B] [Algebra A B]
    (x : Fin 2 → F.NilpotentPoint B) :
    (x 0 + x 1).1 = nilpotentEval A (fun i => (x i).1) (fun i => (x i).2) F.toPowerSeries :=
  evalNilpotent_eq F fun i => (x i).2

/-- **A natural map of nilpotent points is a homomorphism of formal group laws.** -/
theorem exists_hom (η : F.nilpotentPointFunctor ⟶ G.nilpotentPointFunctor) :
    ∃ α : F.Hom G, ∀ (B : CommAlgCat.{u} A) (b : F.NilpotentPoint B), ((η.app B).hom b).1 =
      nilpotentEval A (fun _ : Unit => b.1) (fun _ => b.2) α.toPowerSeries := by
  obtain ⟨f, hf⟩ := exists_series η
  have h0 : f.constantCoeff = 0 :=
    (nilpotentEval_zero f).symm.trans ((hf (.of A A) 0).symm.trans
      (congrArg Subtype.val (map_zero (η.app (.of A A)).hom)))
  refine ⟨⟨f, h0, eq_of_nilpotentEval fun n hb => ?_⟩, hf⟩
  let B : CommAlgCat.{u} A :=
    .of A (MvPolynomial (Fin 2) A ⧸ MvPolynomial.idealOfVars (Fin 2) A ^ n)
  let x (i : Fin 2) : F.NilpotentPoint B := ⟨_, hb i⟩
  let y (i : Fin 2) : G.NilpotentPoint B := (η.app B).hom (x i)
  have hF : IsNilpotent (constantCoeff F.toPowerSeries) := F.zero_constantCoeff ▸ IsNilpotent.zero
  have hX (i : Fin 2) :
      nilpotentEval A _ hb (f.subst (X i : MvPowerSeries (Fin 2) A)) = (y i).1 := by
    refine (nilpotentEval_subst (PowerSeries.HasSubst.X i).const _ hb (fun _ => ?_) f).trans
      ((nilpotentEval_congr (fun _ => nilpotentEval_X _ hb i) f).trans (hf B (x i)).symm)
    exact (nilpotentEval_X (A := A) _ hb i).symm ▸ hb i
  have hs : HasSubst fun i => f.subst (X i : MvPowerSeries (Fin 2) A) :=
    hasSubst_of_constantCoeff_zero fun i =>
      PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X i) f h0
  calc
    _ = nilpotentEval A (fun _ : Unit => nilpotentEval A _ hb F.toPowerSeries)
        (fun _ => isNilpotent_nilpotentEval _ _ hF) f :=
      nilpotentEval_subst
        (PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff).const _ _ _ f
    _ = ((η.app B).hom (x 0 + x 1)).1 :=
      (nilpotentEval_congr (fun _ => (val_add F x).symm) f).trans (hf B (x 0 + x 1)).symm
    _ = (y 0 + y 1).1 := congrArg Subtype.val (map_add (η.app B).hom (x 0) (x 1))
    _ = nilpotentEval A _ (fun i => (y i).2) G.toPowerSeries := val_add G y
    _ = _ := (nilpotentEval_congr (fun i => (hX i).symm) _).trans
      (nilpotentEval_subst hs _ hb (fun i => hX i ▸ (y i).2) _).symm

/-- Homomorphisms that are inverse to one another on nilpotent points are inverse. -/
theorem subst_eq_X {α : F.Hom G} {β : G.Hom F}
    {η : F.nilpotentPointFunctor ⟶ G.nilpotentPointFunctor}
    {θ : G.nilpotentPointFunctor ⟶ F.nilpotentPointFunctor} (h : η ≫ θ = 𝟙 _)
    (hα : ∀ (B : CommAlgCat.{u} A) (b : F.NilpotentPoint B), ((η.app B).hom b).1 =
      nilpotentEval A (fun _ : Unit => b.1) (fun _ => b.2) α.toPowerSeries)
    (hβ : ∀ (B : CommAlgCat.{u} A) (b : G.NilpotentPoint B), ((θ.app B).hom b).1 =
      nilpotentEval A (fun _ : Unit => b.1) (fun _ => b.2) β.toPowerSeries) :
    β.toPowerSeries.subst α.toPowerSeries = PowerSeries.X :=
  powerSeries_ext fun B b hb => by
    let x : F.NilpotentPoint B := ⟨b, hb⟩
    have h1 : ((θ.app B).hom ((η.app B).hom x)).1 = b :=
      congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app h B) x)
    refine Eq.trans ?_
      (h1.trans (nilpotentEval_X (A := A) (fun _ : Unit => b) (fun _ => hb) ()).symm)
    refine (nilpotentEval_subst (PowerSeries.HasSubst.of_constantCoeff_zero'
      α.constantCoeff_eq_zero).const _ _ (fun _ => hα B x ▸ ((η.app B).hom x).2) _).trans ?_
    exact (nilpotentEval_congr (fun _ => (hα B x).symm) _).trans (hβ B ((η.app B).hom x)).symm

/-- **A formal group law is determined by its functor of nilpotent points.** -/
theorem nonempty_iso
    (η : F.nilpotentPointFunctor ≅ (G.nilpotentPointFunctor : CommAlgCat.{u} A ⥤ AddMonCat.{u})) :
    Nonempty (FormalGroup.Iso F G) := by
  obtain ⟨α, hα⟩ := exists_hom η.hom
  obtain ⟨β, hβ⟩ := exists_hom η.inv
  exact ⟨⟨α.toPowerSeries, β.toPowerSeries, α.constantCoeff_eq_zero, β.constantCoeff_eq_zero,
    subst_eq_X η.hom_inv_id hα hβ, subst_eq_X η.inv_hom_id hβ hα, α.map_add, β.map_add⟩⟩

end ComplementaryLemmas
