import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiSite
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# The rigidified Picard functor is the sum of its degree pieces

Let `(X, x)` be a pointed scheme over `B` whose rigidified Picard functor is a sheaf for open
covers. If each functor `Pic^d` is represented by a scheme `P d` and every class has, locally on
the base, one fibre degree, then the rigidified Picard functor is represented by `∐ P`.

## Main results

* `AlgebraicGeometry.HasFibreDegree.eq`: the fibre degree over a non-empty base is unique.
* `AlgebraicGeometry.nonempty_representableBy_sigma`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite TopologicalSpace

noncomputable section

namespace AlgebraicGeometry

namespace Scheme.Modules

/-- An invertible module on an integral scheme has a non-zero section over some open. -/
lemma IsInvertible.exists_section_ne_zero {Y : Scheme.{u}} [IsIntegral Y] {L : Y.Modules}
    (hL : L.IsInvertible) : ∃ (U : Y.Opens) (s : Γ(L, U)), s ≠ 0 := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨V, hy, ⟨e⟩⟩ := hL y
  have : Nonempty (⊤ : V.toScheme.Opens) := ⟨⟨⟨y, hy⟩, trivial⟩⟩
  have : Nonempty V.toScheme := ⟨⟨y, hy⟩⟩
  let o : Γ(SheafOfModules.unit V.toScheme.ringCatSheaf, ⊤) := (1 : Γ(V.toScheme, ⊤))
  refine ⟨V.ι ''ᵁ ⊤, e.inv.app ⊤ o, fun h ↦ ?_⟩
  have h1 := ConcreteCategory.congr_hom
    (congrArg (fun φ : _ ⟶ _ ↦ Hom.app φ (⊤ : V.toScheme.Opens)) e.inv_hom_id) o
  have h0 : (1 : Γ(V.toScheme, ⊤)) = 0 := h1.symm.trans
    ((congrArg (e.hom.app ⊤) h).trans (map_zero (e.hom.app ⊤).hom))
  exact one_ne_zero h0

/-- The degree of a line bundle is unique. -/
lemma HasLineDegree.eq {Y : Scheme.{u}} {K : Type u} [Field K]
    {f : Y ⟶ Spec (CommRingCat.of K)} {L : Y.Modules} (hL : L.IsInvertible) {d d' : ℤ}
    (h : HasLineDegree f L d) (h' : HasLineDegree f L d') : d = d' := by
  obtain ⟨hi, _, -, hdeg⟩ := h
  obtain ⟨_, _, -, hdeg'⟩ := h'
  obtain ⟨U, s, hs⟩ := hL.exists_section_ne_zero
  exact (hdeg U s hs).symm.trans (hdeg' U s hs)

end Scheme.Modules

variable {B : Scheme.{u}} {X : Over B}

/-- The fibre degree over a non-empty base is unique. -/
theorem HasFibreDegree.eq {S : Over B} {L : (X ⊗ S).left.Modules} (hL : L.IsInvertible)
    (q : S.left) {d d' : ℤ} (h : HasFibreDegree L d) (h' : HasFibreDegree L d') : d = d' :=
  let s : Over.mk (S.left.fromSpecResidueField q ≫ S.hom) ⟶ S :=
    Over.homMk (S.left.fromSpecResidueField q) rfl
  Scheme.Modules.HasLineDegree.eq (hL.pullback _) (h (S.left.residueField q) _ s)
    (h' (S.left.residueField q) _ s)

variable (P : ℤ → Over B)

/-- The underlying scheme of a coproduct over `B`. -/
def sigmaLeftIso : (∐ P).left ≅ ∐ fun d ↦ (P d).left :=
  PreservesCoproduct.iso (Over.forget B) P

@[reassoc (attr := simp)]
lemma sigmaι_left_sigmaLeftIso_hom (d : ℤ) :
    (Sigma.ι P d).left ≫ (sigmaLeftIso P).hom = Sigma.ι (fun d ↦ (P d).left) d := by
  have h : Sigma.ι (fun d ↦ (P d).left) d ≫ (sigmaLeftIso P).inv = (Sigma.ι P d).left :=
    ι_comp_sigmaComparison (Over.forget B) P d
  rw [← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

instance isOpenImmersion_sigmaι_left (d : ℤ) : IsOpenImmersion (Sigma.ι P d).left := by
  rw [← Category.comp_id (Sigma.ι P d).left, ← (sigmaLeftIso P).hom_inv_id,
    sigmaι_left_sigmaLeftIso_hom_assoc]
  infer_instance

/-- A morphism into a coproduct over `B` goes, near every point, into one summand. -/
lemma exists_factor_sigmaι {S : Over B} (f : S ⟶ ∐ P) (q : S.left) :
    ∃ (U : Over B) (j : U ⟶ S) (d : ℤ) (a : U ⟶ P d),
      IsOpenImmersion j.left ∧ q ∈ Set.range j.left ∧ j ≫ f = a ≫ Sigma.ι P d := by
  let e := sigmaLeftIso P
  obtain ⟨d, z, hz⟩ : ∃ (d : ℤ) (z : (P d).left),
      Sigma.ι (fun d ↦ (P d).left) d z = e.hom (f.left q) :=
    (sigmaOpenCover fun d ↦ (P d).left).exists_eq _
  have hq : f.left q ∈ Set.range (Sigma.ι P d).left := by
    refine ⟨z, (ConcreteCategory.bijective_of_isIso e.hom.base).1 ?_⟩
    rw [← hz]
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans
      (congrArg (fun φ : (P d).left ⟶ _ ↦ φ z) (sigmaι_left_sigmaLeftIso_hom P d))
  let U : Over B := Over.mk (pullback.fst f.left (Sigma.ι P d).left ≫ S.hom)
  let a : U ⟶ P d := Over.homMk (pullback.snd f.left (Sigma.ι P d).left) (by
    change pullback.snd _ _ ≫ (P d).hom = pullback.fst _ _ ≫ S.hom
    rw [← Over.w (Sigma.ι P d), ← Over.w f, pullback.condition_assoc])
  refine ⟨U, Over.homMk (pullback.fst f.left (Sigma.ι P d).left), d, a,
    (inferInstance : IsOpenImmersion (pullback.fst f.left (Sigma.ι P d).left)), ?_,
    Over.OverMorphism.ext pullback.condition⟩
  change q ∈ Set.range (pullback.fst f.left (Sigma.ι P d).left)
  rw [IsOpenImmersion.range_pullbackFst]
  exact hq

variable (x : 𝟙_ (Over B) ⟶ X)
  (hS : ∀ (S : Over B) (V : S.left.Opens), Function.Surjective ((snd X S).left.app V))

include hS

/-- Classes that agree on an open cover agree. -/
lemma rigidifiedPicard_ext {S : Over B} {ι : Type u} {U : ι → Over B} (j : ∀ i, U i ⟶ S)
    [∀ i, IsOpenImmersion (j i).left] (hcov : ⨆ i, (j i).left.opensRange = ⊤)
    {s t : (rigidifiedPicard x).obj (op S)}
    (h : ∀ i, (rigidifiedPicard x).map (j i).op s = (rigidifiedPicard x).map (j i).op t) :
    s = t :=
  ((Presieve.isSheafFor_arrows_iff _ _).1 (isSheafFor_rigidifiedPicard x (hS S) j hcov)
    (fun i ↦ (rigidifiedPicard x).map (j i).op t) fun i l R a b hab ↦ by
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hab]).unique
    h fun _ ↦ rfl

/-- The rigidified Picard functor is represented by the coproduct of schemes representing its
degree pieces, when every class has locally on the base one fibre degree. -/
theorem nonempty_representableBy_sigma (r : ∀ d, (picardDegreeFunctor x d).RepresentableBy (P d))
    (hdeg : ∀ (S : Over B) (L : RigidifiedLineBundle x S) (q : S.left),
      ∃ (U : Over B) (j : U ⟶ S) (d : ℤ), IsOpenImmersion j.left ∧ q ∈ Set.range j.left ∧
        HasFibreDegree (L.pullback j).bundle.1 d) :
    Nonempty ((rigidifiedPicard x).RepresentableBy (∐ P)) := by
  let F := rigidifiedPicard x
  let v (d : ℤ) : F.obj (op (P d)) := ((r d).homEquiv (𝟙 _)).1
  have key {d : ℤ} {S : Over B} (a : S ⟶ P d) : F.map a.op (v d) = ((r d).homEquiv a).1 :=
    (congrArg Subtype.val ((r d).homEquiv_eq a)).symm
  -- the universal class
  let inc (d : ULift.{u} ℤ) : P d.down ⟶ ∐ P := Sigma.ι P d.down
  have : ∀ d, IsOpenImmersion (inc d).left := fun d ↦ isOpenImmersion_sigmaι_left P d.down
  have hcov : ⨆ d, (inc d).left.opensRange = ⊤ := eq_top_iff.2 fun z _ ↦ by
    obtain ⟨U, j, d, a, -, ⟨p, rfl⟩, h⟩ := exists_factor_sigmaι P (𝟙 (∐ P)) z
    refine Opens.mem_iSup.2 ⟨⟨d⟩, a.left p, ?_⟩
    rw [← Category.comp_id j, h]
    rfl
  obtain ⟨w, hw, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1
    (isSheafFor_rigidifiedPicard x (hS _) inc hcov) (fun d ↦ v d.down) fun d d' R a b hab ↦ by
      by_cases hd : d = d'
      · subst hd
        have : Mono (inc d) := (Over.forget B).mono_of_mono_map
          (inferInstanceAs (Mono (inc d).left))
        rw [(cancel_mono (inc d)).1 hab]
      · have hsq : a.left ≫ Sigma.ι (fun d ↦ (P d).left) d.down =
            b.left ≫ Sigma.ι (fun d ↦ (P d).left) d'.down := by
          rw [← sigmaι_left_sigmaLeftIso_hom, ← sigmaι_left_sigmaLeftIso_hom, ← Category.assoc,
            ← Category.assoc]
          exact congrArg (· ≫ (sigmaLeftIso P).hom) (congrArg CommaMorphism.left hab)
        have : IsEmpty R.left :=
          isEmpty_of_commSq_sigmaι_of_ne (g := fun d ↦ (P d).left) ⟨hsq⟩
            fun h ↦ hd (ULift.ext _ _ h)
        exact rigidifiedPicard_ext x hS (ι := PEmpty.{u + 1}) (U := fun i ↦ i.elim)
          (fun i ↦ i.elim) (eq_top_iff.2 fun z _ ↦ (IsEmpty.false z).elim) fun i ↦ i.elim
  have hw' (d : ℤ) {S : Over B} (a : S ⟶ P d) :
      F.map (a ≫ Sigma.ι P d).op w = ((r d).homEquiv a).1 := by
    rw [op_comp, Functor.map_comp_apply, ← key a]
    exact congrArg _ (hw ⟨d⟩)
  -- morphisms with one class are equal
  have hinj (S : Over B) : Function.Injective fun f : S ⟶ ∐ P ↦ F.map f.op w := by
    intro f g hfg
    refine Over.OverMorphism.ext (Scheme.hom_ext_of_forall _ _ fun q ↦ ?_)
    obtain ⟨U, j, d, a, hj, ⟨p, rfl⟩, hf⟩ := exists_factor_sigmaι P f q
    obtain ⟨U', j', d', b, hj', hp, hg⟩ := exists_factor_sigmaι P (j ≫ g) p
    obtain ⟨p', rfl⟩ := hp
    have hval : ((r d).homEquiv (j' ≫ a)).1 = ((r d').homEquiv b).1 := by
      rw [← hw', ← hw', Category.assoc, ← hf, ← hg]
      simp only [op_comp, Functor.map_comp_apply]
      exact congrArg _ (congrArg _ hfg)
    obtain ⟨L, hL, hLd⟩ := ((r d).homEquiv (j' ≫ a)).2
    obtain ⟨L', hL', hLd'⟩ := ((r d').homEquiv b).2
    obtain ⟨e, -⟩ : L.Isomorphic L' :=
      Quotient.exact (s := RigidifiedLineBundle.setoid x U') (hL.symm.trans (hval.trans hL'))
    obtain rfl := HasFibreDegree.eq L'.bundle.2 p' (hLd.of_iso e) hLd'
    have hab : j' ≫ a = b := (r d).homEquiv.injective (Subtype.ext hval)
    have hk : (j'.left ≫ j.left) ≫ f.left = (j'.left ≫ j.left) ≫ g.left := by
      have h : j' ≫ j ≫ f = j' ≫ j ≫ g := by
        rw [hf, hg, ← hab, Category.assoc]
      simpa [Over.comp_left, Category.assoc] using congrArg CommaMorphism.left h
    refine ⟨(j'.left ≫ j.left).opensRange, ⟨p', Scheme.Hom.comp_apply _ _ _⟩, ?_⟩
    rw [← Scheme.Hom.isoOpensRange_inv_comp (j'.left ≫ j.left), Category.assoc, hk]
    simp only [Category.assoc]
  refine ⟨{
    homEquiv := fun {S} ↦ Equiv.ofBijective (fun f ↦ F.map f.op w) ⟨hinj S, fun c ↦ ?_⟩
    homEquiv_comp := fun f g ↦ Functor.map_comp_apply F g.op f.op w }⟩
  -- every class comes from a morphism
  obtain ⟨M, rfl⟩ := Quotient.exists_rep c
  choose U j d hj hq hM using hdeg S M
  let m (q : S.left) : U q ⟶ ∐ P :=
    (r (d q)).homEquiv.symm ⟨_, M.pullback (j q), rfl, hM q⟩ ≫ Sigma.ι P (d q)
  have hm (q : S.left) : F.map (m q).op w = F.map (j q).op (Quotient.mk'' M) :=
    (hw' _ _).trans (congrArg Subtype.val (Equiv.apply_symm_apply _ _))
  have hSU : ⨆ q, (j q).left.opensRange = ⊤ :=
    eq_top_iff.2 fun q _ ↦ Opens.mem_iSup.2 ⟨q, hq q⟩
  let 𝒰 : S.left.OpenCover := {
    I₀ := S.left, X := fun q ↦ (U q).left, f := fun q ↦ (j q).left,
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      exact ⟨fun q ↦ ⟨q, hq q⟩, hj⟩ }
  have hover (q q' : S.left) : pullback.fst (𝒰.f q) (𝒰.f q') ≫ (m q).left =
      pullback.snd (𝒰.f q) (𝒰.f q') ≫ (m q').left := by
    let R : Over B := Over.mk (pullback.fst (j q).left (j q').left ≫ (U q).hom)
    let a : R ⟶ U q := Over.homMk (pullback.fst (j q).left (j q').left)
    let b : R ⟶ U q' := Over.homMk (pullback.snd (j q).left (j q').left) (by
      change pullback.snd _ _ ≫ (U q').hom = pullback.fst _ _ ≫ (U q).hom
      rw [← Over.w (j q'), ← Over.w (j q), pullback.condition_assoc])
    have hab : a ≫ j q = b ≫ j q' := Over.OverMorphism.ext pullback.condition
    refine congrArg CommaMorphism.left (hinj R (a₁ := a ≫ m q) (a₂ := b ≫ m q') ?_)
    change F.map (a ≫ m q).op w = F.map (b ≫ m q').op w
    refine ((Functor.map_comp_apply F (m q).op a.op w).trans (congrArg _ (hm q))).trans
      (Eq.trans ?_ ((Functor.map_comp_apply F (m q').op b.op w).trans (congrArg _ (hm q'))).symm)
    exact (Functor.map_comp_apply F (j q).op a.op _).symm.trans ((congrArg (fun g : R ⟶ S ↦
      F.map g.op (Quotient.mk'' M)) hab).trans (Functor.map_comp_apply F (j q').op b.op _))
  let φ := Scheme.Cover.glueMorphisms 𝒰 (fun q ↦ (m q).left) hover
  have hφ (q : S.left) : (j q).left ≫ φ = (m q).left := Scheme.Cover.ι_glueMorphisms 𝒰 _ hover q
  let f : S ⟶ ∐ P := Over.homMk φ (Scheme.Cover.hom_ext 𝒰 _ _ fun q ↦ by
    change (j q).left ≫ φ ≫ (∐ P).hom = (j q).left ≫ S.hom
    rw [reassoc_of% hφ q, Over.w (m q), Over.w (j q)])
  refine ⟨f, rigidifiedPicard_ext x hS j hSU fun q ↦ ?_⟩
  change F.map (j q).op (F.map f.op w) = _
  rw [← Functor.map_comp_apply, ← op_comp]
  exact (congrArg (fun g : U q ⟶ ∐ P ↦ F.map g.op w) (Over.OverMorphism.ext (hφ q))).trans (hm q)

end AlgebraicGeometry

end
