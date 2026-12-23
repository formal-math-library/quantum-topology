import Canon.AlgebraicGeometry.DModule.Crystal.IndFinite
import Canon.Lemmas.ComplementaryLemmas.UpperShriek.Example
import Canon.Lemmas.ComplementaryLemmas.UpperShriek.FormalUnion

/-!
# Exceptional inverse images along ind-finite maps

Let `B / J` be finite over `A`.  The pullback of modules along the ind-finite map `Spf B → Spec A`
has an explicit form, `ComplementaryLemmas.formalShriek f J`, and it is also the union of the pullbacks to
the `Spec (B / J ^ n)`.  The two agree, for every system of exceptional inverse images.

* `ComplementaryLemmas.UpperShriek.isColimitIndFiniteCocone`: the explicit form is the union.
* `ComplementaryLemmas.UpperShriek.nonempty_union_iso_formalShriek`: it is the value of every extension of
  the exceptional inverse images to formal schemes.
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace ComplementaryLemmas.UpperShriek

/-- Let `h : R → S` be surjective with finitely generated nilpotent kernel. If `S` is finite over
`Q`, so is `R`. -/
theorem finite_of_comp {Q R S : Type*} [CommRing Q] [CommRing R] [CommRing S] {g : Q →+* R}
    {h : R →+* S} (hs : Function.Surjective h) (hfg : (RingHom.ker h).FG)
    (hN : RingHom.ker h ≤ nilradical R) (hC : (h.comp g).Finite) : g.Finite := by
  algebraize [g, h, h.comp g]
  exact Module.finite_of_surjective_of_ker_le_nilradical (IsScalarTower.toAlgHom Q R S) hs hN hfg

/-- If `S / J` is finite over `R`, so is every `S / J ^ n`. -/
theorem finite_mk_pow_comp {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S} {J : Ideal S}
    (hJ : J.FG) (h : ((Ideal.Quotient.mk J).comp f).Finite) (n : ℕ) :
    ((Ideal.Quotient.mk (J ^ n)).comp f).Finite := by
  rcases n with _ | n
  · have : Subsingleton (S ⧸ J ^ 0) := Ideal.Quotient.subsingleton_iff.2 (by simp)
    exact .of_surjective _ fun x => ⟨0, Subsingleton.elim _ _⟩
  refine finite_of_comp (h := Ideal.Quotient.factor (Ideal.pow_le_self n.succ_ne_zero))
    (Ideal.Quotient.factor_surjective _) ?_ (Thickening.ker_factor_le_nilradical n) h
  rw [Ideal.Quotient.factor_ker]
  exact hJ.map _

variable {A B C : CommRingCat.{u}} [IsNoetherianRing A] [IsNoetherianRing B]
  (sh : CommRingCat.UpperShriek.{u})

/-- For finite maps the inclusion of the sections with support in `Spec C` into the sections on
`Spec B` is composition with `B → C`. -/
theorem finiteIso_supportInclusion {f : A ⟶ B} {p : B ⟶ C} {g : A ⟶ C} (w : f ≫ p = g)
    (hf : f.hom.Finite) (hp : p.hom.Finite) (hg : g.hom.Finite) (hq : f.hom.QuasiFinite)
    (ht : f.hom.FiniteType) (hq' : g.hom.QuasiFinite) (ht' : g.hom.FiniteType)
    (M : ModuleCat.{u} A) (x : (sh.functor g hq' ht').obj M) (b : B) :
    ModuleCat.CoextendScalars.equiv f.hom M ((sh.finiteIso f hq ht hf).hom.app M
      ((supportInclusion sh f p g w hp hq ht hq' ht').app M x)) b =
        ModuleCat.CoextendScalars.equiv g.hom M ((sh.finiteIso g hq' ht' hg).hom.app M x)
          (p.hom b) := by
  subst w
  let u := (sh.finiteIso f hq ht hf).hom.app M
  let v := (sh.finiteIso p (.of_finite hp) (.of_finite hp) hp).hom
  let y := (sh.compIso f p hq ht (.of_finite hp) (.of_finite hp)).hom.app M x
  have h1 : v.app _ ((sh.functor p _ _).map u y) =
      (CommRingCat.coextendScalarsComp f p).hom.app M ((sh.finiteIso _ hq' ht' hg).hom.app M x) :=
    congr(($(sh.compIso_finite f p hq ht (.of_finite hp) (.of_finite hp) hf hp)).hom.app M x)
  have h2 : v.app _ ((sh.functor p _ _).map u y) =
      (ModuleCat.coextendScalars p.hom).map u (v.app _ y) := congr($(v.naturality u) y)
  have h3 := coextendScalarsComp_hom_app_apply f p M ((sh.finiteIso _ hq' ht' hg).hom.app M x) 1 b
  rw [mul_one] at h3
  rw [← h3]
  refine congrArg (fun z => ModuleCat.CoextendScalars.equiv f.hom M z b) (Eq.trans ?_
    (congrArg (fun z => ModuleCat.CoextendScalars.equiv p.hom _ z (1 : C)) (h2.symm.trans h1)))
  simp only [supportInclusion, eqToHom_refl, Category.id_comp]
  rfl

variable (J : Ideal B) (f : A ⟶ B)

/-- The linear maps from `B / J ^ n` as linear maps from `B` that vanish on `J ^ n`. -/
def ofQuotient (n : ℕ) :
    ModuleCat.coextendScalars.{u} (f ≫ CommRingCat.ofHom (Ideal.Quotient.mk (J ^ n))).hom ⋙
      ModuleCat.restrictScalars (Ideal.Quotient.mk (J ^ n)) ⟶ formalShriek f J where
  app M := ModuleCat.ofHom (X := (ModuleCat.restrictScalars (Ideal.Quotient.mk (J ^ n))).obj
      ((ModuleCat.coextendScalars
        (f ≫ CommRingCat.ofHom (Ideal.Quotient.mk (J ^ n))).hom).obj M))
    { toFun φ := formalShriek.mk ((ModuleCat.CoextendScalars.equiv _ M φ).toAddMonoidHom.comp
          (Ideal.Quotient.mk (J ^ n)).toAddMonoidHom)
        (fun a b => (ModuleCat.CoextendScalars.equiv _ M φ).map_smul a
          (Ideal.Quotient.mk (J ^ n) b))
        ⟨n, fun b hb => by
          have h : Ideal.Quotient.mk (J ^ n) b = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hb
          exact (congrArg (ModuleCat.CoextendScalars.equiv _ M φ) h).trans (map_zero _)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  naturality _ _ _ := rfl

variable (hq : ((Ideal.Quotient.mk J).comp f.hom).QuasiFinite)
  (ht : ((Ideal.Quotient.mk J).comp f.hom).FiniteType)
  (hf : ((Ideal.Quotient.mk J).comp f.hom).Finite)

/-- The pullback to `Spec (B / J ^ n)` consists of the linear maps from `B / J ^ n`. -/
def stageIso (n : ℕ) : formalStage sh J f hq ht n ≅
    ModuleCat.coextendScalars (f ≫ CommRingCat.ofHom (Ideal.Quotient.mk (J ^ n))).hom :=
  sh.finiteIso _ _ _ (finite_mk_pow_comp (IsNoetherian.noetherian J) hf n)

/-- The pullback to `Spec (B / J ^ n)` in the pullback to `Spf B`. -/
def indFiniteLeg (n : ℕ) : (formalSystem sh J f hq ht).obj n ⟶ formalShriek f J :=
  Functor.whiskerRight (stageIso sh J f hq ht hf n).hom
    (ModuleCat.restrictScalars (Ideal.Quotient.mk (J ^ n))) ≫ ofQuotient J f n

theorem indFiniteLeg_map_succ (n : ℕ) :
    (formalSystem sh J f hq ht).map (homOfLE n.le_succ) ≫ indFiniteLeg sh J f hq ht hf (n + 1) =
      indFiniteLeg sh J f hq ht hf n := by
  refine NatTrans.ext (funext fun M => ModuleCat.hom_ext (LinearMap.ext fun x =>
    formalShriek.ext fun b => ?_))
  change formalShriek.eval ((indFiniteLeg sh J f hq ht hf (n + 1)).app M
    (((formalSystem sh J f hq ht).map (homOfLE n.le_succ)).app M x)) b = _
  rw [formalSystem_map_succ]
  exact finiteIso_supportInclusion sh
    (f := f ≫ CommRingCat.ofHom (Ideal.Quotient.mk (J ^ (n + 1))))
    (p := CommRingCat.ofHom (Ideal.Quotient.factorPowSucc J n))
    (g := f ≫ CommRingCat.ofHom (Ideal.Quotient.mk (J ^ n))) rfl
    (finite_mk_pow_comp (IsNoetherian.noetherian J) hf (n + 1)) _
    (finite_mk_pow_comp (IsNoetherian.noetherian J) hf n) _ _ _ _ M x
    (Ideal.Quotient.mk (J ^ (n + 1)) b)

theorem indFiniteLeg_injective (n : ℕ) (M : ModuleCat.{u} A) :
    Function.Injective ((indFiniteLeg sh J f hq ht hf n).app M) := by
  intro x y h
  refine (ConcreteCategory.bijective_of_isIso ((stageIso sh J f hq ht hf n).hom.app M)).1
    (ModuleCat.CoextendScalars.ext (LinearMap.ext fun b => ?_))
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact congrArg (formalShriek.eval · b) h

theorem exists_indFiniteLeg_eq (M : ModuleCat.{u} A) (φ : (formalShriek f J).obj M) :
    ∃ (n : ℕ) (x : ((formalSystem sh J f hq ht).obj n).obj M),
      (indFiniteLeg sh J f hq ht hf n).app M x = φ := by
  obtain ⟨n, hn⟩ := formalShriek.exists_eval_eq_zero φ
  have key {b b' : B} (h : Ideal.Quotient.mk (J ^ n) b = Ideal.Quotient.mk (J ^ n) b') :
      formalShriek.eval φ b = formalShriek.eval φ b' := by
    rw [← sub_eq_zero, ← map_sub]
    exact hn _ (Ideal.Quotient.eq.1 h)
  choose σ hσ using Ideal.Quotient.mk_surjective (I := J ^ n)
  have hadd (c d : B ⧸ J ^ n) : formalShriek.eval φ (σ (c + d)) =
      formalShriek.eval φ (σ c) + formalShriek.eval φ (σ d) := by
    rw [← map_add]
    exact key (by rw [hσ, map_add, hσ, hσ])
  have hsmul (a : A) (c : B ⧸ J ^ n) : formalShriek.eval φ (σ (Ideal.Quotient.mk (J ^ n) (f.hom a) *
      c)) = a • formalShriek.eval φ (σ c) := by
    rw [← formalShriek.eval_mul]
    exact key (by rw [hσ, map_mul, hσ])
  let g := f ≫ CommRingCat.ofHom (Ideal.Quotient.mk (J ^ n))
  let ψ : (ModuleCat.coextendScalars g.hom).obj M := (ModuleCat.CoextendScalars.equiv g.hom M).symm
    { toFun c := formalShriek.eval φ (σ c)
      map_add' := hadd
      map_smul' := hsmul }
  let e := stageIso sh J f hq ht hf n
  exact ⟨n, e.inv.app M ψ, formalShriek.ext fun b => (congrArg (fun z =>
    ModuleCat.CoextendScalars.equiv g.hom M z (Ideal.Quotient.mk (J ^ n) b))
      congr(($e.inv_hom_id).app M ψ)).trans (key (hσ _))⟩

/-- The pullbacks to the `Spec (B / J ^ n)` with their inclusions into the pullback to `Spf B`. -/
def indFiniteCocone : Cocone (formalSystem sh J f hq ht) where
  pt := formalShriek f J
  ι := NatTrans.ofSequence (G := (Functor.const ℕ).obj (formalShriek f J))
    (indFiniteLeg sh J f hq ht hf) fun n =>
      (indFiniteLeg_map_succ sh J f hq ht hf n).trans (Category.comp_id _).symm

/-- **The explicit pullback along an ind-finite map is the union of the pullbacks to the
`Spec (B / J ^ n)`.** -/
def isColimitIndFiniteCocone : IsColimit (indFiniteCocone sh J f hq ht hf) :=
  have := preservesSmallestFilteredColimits_of_preservesFilteredColimits (forget (ModuleCat.{u} B))
  have : PreservesColimitsOfShape ℕ (forget (ModuleCat.{u} B)) :=
    PreservesFilteredColimitsOfSize.preserves_filtered_colimits ℕ
  have : ReflectsColimitsOfShape ℕ (forget (ModuleCat.{u} B)) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  evaluationJointlyReflectsColimits _ fun M =>
    isColimitOfReflects (forget (ModuleCat.{u} B)) <| Types.FilteredColimit.isColimitOf' _ _
      (fun φ => by
        obtain ⟨n, x, hx⟩ := exists_indFiniteLeg_eq sh J f hq ht hf M φ
        exact ⟨n, x, hx.symm⟩)
      fun n x y h => ⟨n, 𝟙 n, congrArg _ (indFiniteLeg_injective sh J f hq ht hf n M h)⟩

/-- **The explicit pullback along an ind-finite map is the value of every extension of the
exceptional inverse images to formal schemes.** -/
theorem nonempty_union_iso_formalShriek {sh : CommRingCat.UpperShriek.{u}} (E : sh.FormalExtension)
    (I : Ideal A) (J : Ideal B) [IsAdicComplete I A] [IsAdicComplete J B] (f : A ⟶ B)
    (hIJ : I ≤ J.comap f.hom) (hq : (Ideal.quotientMap J f.hom hIJ).QuasiFinite)
    (ht : (Ideal.quotientMap J f.hom hIJ).FiniteType)
    (hf : ((Ideal.Quotient.mk J).comp f.hom).Finite) :
    Nonempty ((E.union I J f hIJ hq ht).cocone.pt ≅ formalShriek f J) :=
  ⟨(E.union I J f hIJ hq ht).isColimit.coconePointUniqueUpToIso
    (isColimitIndFiniteCocone sh J f _ _ hf)⟩

end ComplementaryLemmas.UpperShriek
