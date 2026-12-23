import Canon.CobordismProgram.Descent.Proofs.Horn
import Canon.Lemmas.CobordismProgram.Bisimplicial.DiagonalMono
import Canon.Lemmas.HigherCat.RowPresentationInvariance

/-!
# Extending a sharp map along horns

Let `q : R ⟶ B` be sharp. Attach to `B` a simplex along every map out of a given horn, and to `R`
the product of the simplex with the base change of `q` to the horn. The new map is sharp, both
inclusions are weak homotopy equivalences and base changes to the old base are unchanged up to weak
homotopy equivalence.

## Main definitions

* `CobordismProgram.Descent.pairMap`: the map of base changes given by a map of maps.

## Main results

* `CobordismProgram.Descent.IsSharp.exists_extension_step`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open SSet (baseChange.complex baseChange.map)

namespace CobordismProgram.Descent

open HigherCat

variable {R R' B B' A A' : SSet.{u}}

/-- A map of maps gives a map of base changes. -/
def pairMap {q : R ⟶ B} {q' : R' ⟶ B'} (k : R ⟶ R') (j : B ⟶ B') (w : k ≫ q' = q ≫ j)
    (a : A ⟶ B) :
    (baseChange.complex a q : SSet.{u}) ⟶ baseChange.complex (a ≫ j) q' :=
  SSet.Subcomplex.lift (lift (toSource a q ≫ k) (toBase a q)) (by
    rintro l - ⟨⟨⟨x, t⟩, hx⟩, rfl⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app w l) x).trans
      (congrArg (j.app l) (show q.app l x = a.app l t from hx)))

/-- A pair of comparable sharp maps with equivalent base changes: the second is sharp over the
simplices that come from the first base. -/
theorem isWeakEquivalence_reindex_of_pairMap {q : R ⟶ B} {q' : R' ⟶ B'} {k : R ⟶ R'} {j : B ⟶ B'}
    (w : k ≫ q' = q ≫ j) {a : A ⟶ B} {a' : A' ⟶ B} (c : A' ⟶ A) (h : c ≫ a = a')
    (hc : IsWeakEquivalence (reindex c h q))
    (ha : ∀ {W : SSet.{u}} (b : W ⟶ B), IsWeakEquivalence (pairMap k j w b))
    {h' : c ≫ a ≫ j = a' ≫ j} : IsWeakEquivalence (reindex c h' q') :=
  (ha a').of_comp_left (show IsWeakEquivalence (reindex c h q ≫ pairMap k j w a) from
    hc.comp (ha a))

/-- Two simplices of a corner that meet in a pushout along an injection lie in its image. -/
theorem mem_range_of_inr_eq_inr {X₁ X₂ X₃ X₄ : Type u} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃}
    {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄} (sq : IsPushout t l r b) {x y : X₃} (e : b x = b y)
    (hne : x ≠ y) : x ∈ Set.range l := by
  by_contra hx
  let f : X₄ ⟶ ULift.{u} Prop := sq.desc (↾fun _ ↦ ⟨False⟩) (↾fun z ↦ ⟨z = x⟩) (by
    ext z
    exact ⟨False.elim, fun h ↦ hx ⟨z, h⟩⟩)
  have hf : ∀ z, f (b z) = ⟨z = x⟩ := ConcreteCategory.congr_hom (sq.inr_desc _ _ _)
  have h := (hf x).symm.trans ((congrArg f e).trans (hf y))
  exact hne ((Eq.mp (congrArg ULift.down h) rfl).symm)

section Step

variable {n : ℕ} (i : Fin (n + 2))

/-- The maps of the horn into `B`, as a discrete simplicial set. -/
abbrev hornMaps (B : SSet.{u}) : SSet.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).obj
    (((Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ B)

/-- The evaluation of all maps out of the horn. -/
def hornEval (B : SSet.{u}) :
    ((Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ hornMaps i B ⟶ B where
  app l := ↾fun z ↦ z.2.app l z.1
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun z ↦ NatTrans.naturality_apply z.2 f z.1

/-- **A sharp map extends along a horn filling**: all maps from the horn get filled, both
inclusions are weak homotopy equivalences and base changes to the old base are equivalent. -/
theorem IsSharp.exists_extension_step {q : R ⟶ B} (hq : IsSharp q) :
    ∃ (B' R' : SSet.{u}) (j : B ⟶ B') (k : R ⟶ R') (q' : R' ⟶ B') (w : k ≫ q' = q ≫ j),
      Mono j ∧ IsSharp q' ∧ IsWeakEquivalence j ∧ IsWeakEquivalence k ∧
      (∀ {A : SSet.{u}} (a : A ⟶ B), IsWeakEquivalence (pairMap k j w a)) ∧
      ∀ σ : ((Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ B,
        ∃ τ : Δ[n + 1] ⟶ B', Λ[n + 1, i].ι ≫ τ = σ ≫ j := by
  let L : (Δ[n + 1] : SSet.{u}).Subcomplex := Λ[n + 1, i]
  let S : SSet.{u} := hornMaps i B
  let c : (L : SSet.{u}) ⊗ S ⟶ B := hornEval i B
  let Rc : SSet.{u} := baseChange.complex c q
  let ψ : Rc ⟶ R := toSource c q
  let φl : Rc ⟶ (L : SSet.{u}) ⊗ Rc := lift (Descent.toBase c q ≫ fst _ _) (𝟙 Rc)
  let φ : Rc ⟶ Δ[n + 1] ⊗ Rc := lift (Descent.toBase c q ≫ fst _ _ ≫ L.ι) (𝟙 Rc)
  let ρ : Rc ⟶ S := Descent.toBase c q ≫ snd _ _
  let πl : (L : SSet.{u}) ⊗ Rc ⟶ (L : SSet.{u}) ⊗ S := (L : SSet.{u}) ◁ ρ
  let π : Δ[n + 1] ⊗ Rc ⟶ Δ[n + 1] ⊗ S := Δ[n + 1] ◁ ρ
  have hL : IsWeakEquivalence L.ι :=
    fun W _ ↦ HomotopyClass.precomp_bijective_of_anodyneExtensions
      (SSet.anodyneExtensions.horn_ι i) W
  have : Mono (L.ι ▷ S) := by
    have : ∀ l, Mono ((L.ι ▷ S).app l) := fun l ↦ (mono_iff_injective _).2 fun z z' e ↦
      Prod.ext (Subtype.ext (congrArg (fun p : (Δ[n + 1] ⊗ S : SSet.{u}).obj l ↦ p.1) e))
        (congrArg (fun p : (Δ[n + 1] ⊗ S : SSet.{u}).obj l ↦ p.2) e)
    exact NatTrans.mono_of_mono_app _
  have : Mono φ := by
    have e : φ ≫ snd _ Rc = 𝟙 Rc := lift_snd _ _
    exact mono_of_mono_fac e
  have hφ : IsWeakEquivalence φ := by
    have hsnd : IsWeakEquivalence (snd (Δ[0] : SSet.{u}) Rc) := isWeakEquivalence_of_bijective _
      fun l ↦ ⟨fun z z' e ↦ Prod.ext (SSet.stdSimplex.objEquiv.injective
        (SimplexCategory.isTerminalZero.hom_ext _ _)) e, fun y ↦
          ⟨(SSet.stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from _), y), rfl⟩⟩
    refine ((isWeakEquivalence_stdSimplex_from.tensor_right Rc).comp hsnd).of_comp_right ?_
    rw [whiskerRight_snd, lift_snd]
    exact isWeakEquivalence_id Rc
  let sqB := IsPushout.of_hasPushout c (L.ι ▷ S)
  let sqR := IsPushout.of_hasPushout ψ φ
  let j : B ⟶ pushout c (L.ι ▷ S) := pushout.inl _ _
  let h : Δ[n + 1] ⊗ S ⟶ pushout c (L.ι ▷ S) := pushout.inr _ _
  let q' : pushout ψ φ ⟶ pushout c (L.ι ▷ S) := pushout.desc (q ≫ j) (π ≫ h) (by
    rw [show φ ≫ π ≫ h = Descent.toBase c q ≫ L.ι ▷ S ≫ h from rfl, ← sqB.w,
      ← (isPullback c q).w_assoc])
  have w : pushout.inl ψ φ ≫ q' = q ≫ j := pushout.inl_desc _ _ _
  -- elements of the two pushouts
  have sqBl := fun l ↦ sqB.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj l)
  have sqRl := fun l ↦ sqR.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj l)
  have hjinj : ∀ l, Function.Injective (j.app l) := fun l ↦
    Types.pushoutCocone_inr_injective_of_isColimit (sqBl l).flip.isColimit
      ((mono_iff_injective ((L.ι ▷ S).app l)).1 inferInstance)
  have hjmono : Mono j :=
    have : ∀ l, Mono (j.app l) := fun l ↦ (mono_iff_injective _).2 (hjinj l)
    NatTrans.mono_of_mono_app _
  have hBeq : ∀ l (y : B.obj l) (z : (Δ[n + 1] ⊗ S : SSet.{u}).obj l), j.app l y = h.app l z →
      ∃ x, c.app l x = y ∧ (L.ι ▷ S).app l x = z := fun l y z e ↦ by
    obtain ⟨x, hx, hx'⟩ := (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit
      (sqBl l).flip.isColimit ((mono_iff_injective ((L.ι ▷ S).app l)).1 inferInstance) z y).1 e.symm
    exact ⟨x, hx', hx⟩
  have hReq : ∀ l (y : R.obj l) (z : (Δ[n + 1] ⊗ Rc : SSet.{u}).obj l),
      (pushout.inl ψ φ).app l y = (pushout.inr ψ φ).app l z →
      ∃ x, ψ.app l x = y ∧ φ.app l x = z := fun l y z e ↦ by
    obtain ⟨x, hx, hx'⟩ := (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit
      (sqRl l).flip.isColimit ((mono_iff_injective (φ.app l)).1 inferInstance) z y).1 e.symm
    exact ⟨x, hx', hx⟩
  have hq' : ∀ l (z : (Δ[n + 1] ⊗ Rc : SSet.{u}).obj l),
      q'.app l ((pushout.inr ψ φ).app l z) = h.app l (π.app l z) := fun l z ↦
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (show pushout.inr ψ φ ≫ q' = π ≫ h from pushout.inr_desc _ _ _) l) z
  have hw : ∀ l (y : R.obj l), q'.app l ((pushout.inl ψ φ).app l y) = j.app l (q.app l y) :=
    fun l y ↦ ConcreteCategory.congr_hom (NatTrans.congr_app w l) y
  have hsq : ∀ l (x : Rc.obj l),
      (pushout.inl ψ φ).app l (ψ.app l x) = (pushout.inr ψ φ).app l (φ.app l x) := fun l x ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app sqR.w l) x
  -- base changes to the old base
  have hu' : IsUniversal φl πl := by
    refine isUniversal_of_fibrewise (f := φl) (π := πl) ?_ (isSharp_whiskerLeft _ ρ) fun t ↦ ?_
    · exact hq.toBase c
    let s : (L : SSet.{u}) ⟶ B := (t.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _))).2
    have hs : ∀ l (u : (Δ[0] : SSet.{u}).obj l), (t.app l u).2 = s := fun l u ↦ by
      have hu : u = (Δ[0] : SSet.{u}).map (SimplexCategory.isTerminalZero.from l.unop).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 _)) :=
        SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
      rw [hu, NatTrans.naturality_apply t]
      rfl
    let x : Δ[0] ⟶ (L : SSet.{u}) := t ≫ fst _ _
    have hts : x ≫ s = t ≫ c := by
      ext l u
      change s.app l (t.app l u).1 = (t.app l u).2.app l (t.app l u).1
      rw [hs]
    let g : (baseChange.complex t πl : SSet.{u}) ⟶ baseChange.complex s q :=
      SSet.Subcomplex.lift
        (lift (toSource t πl ≫ snd _ _ ≫ ψ)
          (toSource t πl ≫ snd _ _ ≫ Descent.toBase c q ≫ fst _ _)) (by
        rintro l - ⟨⟨⟨⟨y, ⟨⟨r, z⟩, hz⟩⟩, u⟩, hu⟩, rfl⟩
        have e : z.2 = s :=
          (congrArg (fun p : ((L : SSet.{u}) ⊗ S).obj l ↦ p.2) hu).trans (hs l u)
        exact (show q.app l r = z.2.app l z.1 from hz).trans (by rw [e]; rfl))
    have hg : IsWeakEquivalence g := isWeakEquivalence_of_bijective _ fun l ↦ by
      refine ⟨?_, fun ⟨⟨r, z⟩, hz⟩ ↦ ?_⟩
      · rintro ⟨⟨⟨y, ⟨⟨r, z⟩, hz⟩⟩, u⟩, hu⟩ ⟨⟨⟨y', ⟨⟨r', z'⟩, hz'⟩⟩, u'⟩, hu'⟩ e
        obtain ⟨rfl, ez⟩ := Prod.mk.inj (congrArg Subtype.val e)
        obtain rfl : u = u' :=
          SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
        obtain ⟨e₁, e₂⟩ := Prod.mk.inj ((show (y, z.2) = t.app l u from hu).trans
          (show t.app l u = (y', z'.2) from hu'.symm))
        obtain rfl : z = z' := Prod.ext ez e₂
        subst e₁
        rfl
      · let u : (Δ[0] : SSet.{u}).obj l :=
          SSet.stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from _)
        exact ⟨⟨(((t.app l u).1, ⟨(r, (z, s)), hz⟩), u), Prod.ext rfl (hs l u).symm⟩, rfl⟩
    refine hg.of_comp_right ?_
    have hx : ∀ {b : Δ[0] ⟶ B} (e : x ≫ s = b), IsWeakEquivalence (reindex x e q) := by
      rintro _ rfl
      exact (isWeakEquivalence_of_bijective _ (compMap_bijective s x q)).of_comp_left
        (show IsWeakEquivalence (compMap s x q ≫ reindex x rfl q) from by
          rw [show compMap s x q ≫ reindex x rfl q = toSource x (Descent.toBase s q) from ?_]
          · exact (hq.toBase s).isWeakEquivalence_toSource_horn x
          · ext l ⟨⟨⟨⟨r, z⟩, hz⟩, u⟩, hu⟩
            exact Subtype.ext (Prod.ext rfl (show x.app l u = z from hu.symm)))
    rw [show baseChange.map t φl rfl ≫ g = compMap c t q ≫ reindex x hts q from ?_]
    · exact (isWeakEquivalence_of_bijective _ (compMap_bijective c t q)).comp (hx hts)
    · ext l ⟨⟨⟨⟨r, z⟩, hz⟩, u⟩, hu⟩
      obtain rfl : z = t.app l u := hu
      rfl
  have hu : IsUniversal φl (πl ≫ c) := hu'.postcomp c
  have hpair : ∀ {A : SSet.{u}} (a : A ⟶ B),
      IsWeakEquivalence (pairMap (pushout.inl ψ φ) j w a) := fun {A} a ↦ by
    have hm := isPushout_map (a ≫ j) sqR q'
    let e₁ : (baseChange.complex a q : SSet.{u}) ⟶
        baseChange.complex (a ≫ j) (pushout.inl ψ φ ≫ q') :=
      SSet.Subcomplex.lift (baseChange.complex a q).ι (by
        rintro l - ⟨⟨⟨y, t⟩, hy⟩, rfl⟩
        exact (hw l y).trans (congrArg (j.app l) hy))
    have he₁ : IsWeakEquivalence e₁ := isWeakEquivalence_of_bijective _ fun l ↦
      ⟨fun z z' e ↦ Subtype.ext (congrArg Subtype.val e :),
        fun ⟨⟨y, t⟩, hy⟩ ↦ ⟨⟨(y, t), hjinj l ((hw l y).symm.trans hy)⟩, rfl⟩⟩
    let e₂ : (baseChange.complex a (πl ≫ c) : SSet.{u}) ⟶
        baseChange.complex (a ≫ j) (pushout.inr ψ φ ≫ q') :=
      SSet.Subcomplex.lift ((baseChange.complex a (πl ≫ c)).ι ≫ (L.ι ▷ Rc) ▷ A) (by
        rintro l - ⟨⟨⟨z, t⟩, hz⟩, rfl⟩
        refine (hq' l _).trans ((Eq.symm ?_).trans (congrArg (j.app l) hz))
        exact ConcreteCategory.congr_hom (NatTrans.congr_app sqB.w l) (πl.app l z))
    have he₂ : IsWeakEquivalence e₂ := isWeakEquivalence_of_bijective _ fun l ↦ by
      refine ⟨?_, fun ⟨⟨⟨v, rc⟩, t⟩, hz⟩ ↦ ?_⟩
      · rintro ⟨⟨⟨y, rc⟩, t⟩, hz⟩ ⟨⟨⟨y', rc'⟩, t'⟩, hz'⟩ e
        obtain ⟨e₁, rfl⟩ := Prod.mk.inj (congrArg Subtype.val e)
        obtain ⟨ey, rfl⟩ := Prod.mk.inj e₁
        obtain rfl : y = y' := Subtype.ext ey
        rfl
      · obtain ⟨⟨y, s⟩, hy, hy'⟩ := hBeq l _ _ ((hq' l (v, rc)).symm.trans hz).symm
        obtain ⟨hv, hs⟩ := Prod.mk.inj (show (y.1, s) = (v, ρ.app l rc) from hy')
        refine ⟨⟨((y, rc), t), ?_⟩, Subtype.ext (Prod.ext (Prod.ext hv rfl) rfl)⟩
        change c.app l (y, ρ.app l rc) = a.app l t
        rw [← hs]
        exact hy
    have hmap : IsWeakEquivalence (baseChange.map (a ≫ j) (π' := pushout.inr ψ φ ≫ q') φ
        (π := ψ ≫ pushout.inl ψ φ ≫ q') (by rw [sqR.w_assoc])) := by
      let e₃ : (baseChange.complex a (φl ≫ πl ≫ c) : SSet.{u}) ⟶
          baseChange.complex (a ≫ j) (ψ ≫ pushout.inl ψ φ ≫ q') :=
        SSet.Subcomplex.lift (baseChange.complex a (φl ≫ πl ≫ c)).ι (by
          rintro l - ⟨⟨⟨y, t⟩, hy⟩, rfl⟩
          exact (hw l _).trans (congrArg (j.app l) ((show q.app l y.1.1 = _ from y.2).trans hy)))
      have he₃ : IsWeakEquivalence e₃ := isWeakEquivalence_of_bijective _ fun l ↦
        ⟨fun z z' e ↦ Subtype.ext (congrArg Subtype.val e :),
          fun ⟨⟨y, t⟩, hy⟩ ↦ ⟨⟨(y, t),
            (show q.app l y.1.1 = _ from y.2).symm.trans (hjinj l ((hw l _).symm.trans hy))⟩,
            rfl⟩⟩
      exact he₃.of_comp_left
        (show IsWeakEquivalence (baseChange.map a φl rfl ≫ e₂) from
          (hu.isWeakEquivalence_map rfl a).comp he₂)
    have : Mono (baseChange.map (a ≫ j) (π' := pushout.inr ψ φ ≫ q') φ
        (π := ψ ≫ pushout.inl ψ φ ≫ q') (by rw [sqR.w_assoc])) := by
      have : ∀ l, Mono ((baseChange.map (a ≫ j) (π' := pushout.inr ψ φ ≫ q') φ
          (π := ψ ≫ pushout.inl ψ φ ≫ q') (by rw [sqR.w_assoc])).app l) := fun l ↦
        (mono_iff_injective _).2
          (map_injective _ φ _ l ((mono_iff_injective _).1 inferInstance))
      exact NatTrans.mono_of_mono_app _
    exact show IsWeakEquivalence (e₁ ≫ baseChange.map (a ≫ j) (pushout.inl ψ φ) rfl) from
      he₁.comp (isWeakEquivalence_inr_of_isPushout hm.flip hmap)
  refine ⟨_, _, j, pushout.inl ψ φ, q', w, inferInstance, fun m σ v ↦ ?_,
    isWeakEquivalence_inr_of_isPushout sqB.flip (hL.tensor_right S),
    isWeakEquivalence_inr_of_isPushout sqR.flip hφ, hpair, fun σ ↦ ?_⟩
  · -- a simplex of the new base comes from `B` or from the attached simplices
    rcases Types.eq_or_eq_of_isPushout (sqBl (op ⦋m⦌)) (SSet.yonedaEquiv σ) with
      ⟨y, hy⟩ | ⟨z, hz⟩
    · obtain rfl : σ = SSet.yonedaEquiv.symm y ≫ j :=
        SSet.yonedaEquiv.injective (hy.symm.trans (by
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          rfl))
      exact isWeakEquivalence_reindex_of_pairMap w v rfl (hq (SSet.yonedaEquiv.symm y) v) hpair
    · obtain rfl : σ = SSet.yonedaEquiv.symm z ≫ h :=
        SSet.yonedaEquiv.injective (hz.symm.trans (by
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          rfl))
      let e : ∀ {A : SSet.{u}} (a : A ⟶ Δ[n + 1] ⊗ S),
          (baseChange.complex a π : SSet.{u}) ⟶ baseChange.complex (a ≫ h) q' := fun a ↦
        SSet.Subcomplex.lift ((baseChange.complex a π).ι ≫ pushout.inr ψ φ ▷ _) (by
          rintro l - ⟨⟨⟨y, t⟩, hy⟩, rfl⟩
          exact (hq' l y).trans (congrArg (h.app l) hy))
      have he : ∀ {A : SSet.{u}} (a : A ⟶ Δ[n + 1] ⊗ S), IsWeakEquivalence (e a) := fun {A} a ↦ by
        have hinj : ∀ l, Function.Injective ((e a).app l) := fun l ↦ by
          rintro ⟨⟨y, t⟩, hy⟩ ⟨⟨y', t'⟩, hy'⟩ e'
          obtain ⟨ey, rfl⟩ := Prod.mk.inj (congrArg Subtype.val e')
          change π.app l y = a.app l t at hy
          change π.app l y' = a.app l t at hy'
          obtain rfl : y = y' := by
            by_cases hmem : y ∈ Set.range (φ.app l)
            · obtain ⟨x, rfl⟩ := hmem
              obtain ⟨x', hx, rfl⟩ := hReq l (ψ.app l x) y'
                ((hsq l x).trans ey)
              have ex : (Descent.toBase c q).app l x' = (Descent.toBase c q).app l x :=
                (mono_iff_injective ((L.ι ▷ S).app l)).1 inferInstance
                  (show π.app l (φ.app l x') = π.app l (φ.app l x) from hy'.trans hy.symm)
              obtain rfl : x' = x := Subtype.ext (Prod.ext hx ex)
              rfl
            · by_contra hne
              exact hmem (mem_range_of_inr_eq_inr (sqRl l) ey hne)
          rfl
        let K : SSet.{u} := baseChange.complex (a ≫ h) q'
        let a' : (baseChange.complex a (L.ι ▷ S) : SSet.{u}) ⟶ (L : SSet.{u}) ⊗ S := toSource _ _
        have hwa : ∀ l (z : (baseChange.complex a (L.ι ▷ S) : SSet.{u}).obj l),
            h.app l (a.app l z.1.2) = j.app l (c.app l z.1.1) := fun l z ↦
          (congrArg (h.app l) z.2.symm).trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app sqB.w l) z.1.1).symm
        let P : SSet.{u} := baseChange.complex ((a' ≫ c) ≫ j) q'
        let ω : P ⟶ K := SSet.Subcomplex.lift
          ((baseChange.complex ((a' ≫ c) ≫ j) q').ι ≫ _ ◁ Descent.toBase a (L.ι ▷ S)) (by
            rintro l - ⟨⟨⟨y, z⟩, hy⟩, rfl⟩
            exact Eq.trans hy (hwa l z).symm)
        let m : (baseChange.complex a' πl : SSet.{u}) ⟶ P :=
          SSet.Subcomplex.lift ((baseChange.complex a' πl).ι ≫
            (L.ι ▷ Rc ≫ pushout.inr ψ φ) ▷ _) (by
            rintro l - ⟨⟨⟨y, z⟩, hy⟩, rfl⟩
            refine (hq' l _).trans (Eq.trans ?_ (congrArg (fun x ↦ j.app l (c.app l x)) hy))
            exact (ConcreteCategory.congr_hom (NatTrans.congr_app sqB.w l) (πl.app l y)).symm)
        have hm : IsWeakEquivalence m := by
          refine (hu'.isWeakEquivalence_map rfl a').of_comp_left ?_
          rw [show baseChange.map a' φl rfl ≫ m =
            compMap c a' q ≫ pairMap (pushout.inl ψ φ) j w (a' ≫ c) from ?_]
          · exact (isWeakEquivalence_of_bijective _ (compMap_bijective c a' q)).comp (hpair _)
          · ext l ⟨⟨x, z⟩, hx⟩
            exact Subtype.ext (Prod.ext
              (hsq l x).symm rfl)
        have hmm : ∀ l (z : (baseChange.complex a' πl : SSet.{u}).obj l),
            ω.app l (m.app l z) ∈ (SSet.Subcomplex.range (e a)).obj l := fun l ⟨⟨y, x⟩, hy⟩ ↦
          ⟨⟨((L.ι ▷ Rc).app l y, x.1.2),
            (congrArg ((L.ι ▷ S).app l) hy).trans x.2⟩, rfl⟩
        have hU : IsWeakEquivalence ((SSet.Subcomplex.range (e a)).preimage ω).ι := by
          let m' : (baseChange.complex a' πl : SSet.{u}) ⟶
              ((SSet.Subcomplex.range (e a)).preimage ω : SSet.{u}) :=
            SSet.Subcomplex.lift m (by rintro l - ⟨z, rfl⟩; exact hmm l z)
          refine (isWeakEquivalence_of_bijective m' fun l ↦ ⟨?_, ?_⟩).of_comp_left hm
          · rintro ⟨⟨y, x⟩, hy⟩ ⟨⟨y', x'⟩, hy'⟩ e'
            obtain ⟨ey, rfl⟩ := Prod.mk.inj (congrArg (fun p ↦ p.1.1) e')
            have := hinj l (a₁ := ⟨((L.ι ▷ Rc).app l y, x.1.2),
                (congrArg ((L.ι ▷ S).app l) hy).trans x.2⟩)
              (a₂ := ⟨((L.ι ▷ Rc).app l y', x.1.2),
                (congrArg ((L.ι ▷ S).app l) hy').trans x.2⟩) (Subtype.ext (Prod.ext ey rfl))
            obtain ⟨e₁, e₂⟩ := Prod.mk.inj (congrArg (fun p ↦ p.1.1) this)
            obtain rfl : y = y' := Prod.ext (Subtype.ext e₁) e₂
            rfl
          · rintro ⟨⟨⟨y, x⟩, hy⟩, ⟨⟨⟨v, rc⟩, t⟩, hz⟩, hzy⟩
            obtain ⟨ey, rfl⟩ := Prod.mk.inj (congrArg Subtype.val hzy)
            obtain ⟨hv, hs⟩ := Prod.mk.inj
              (show (x.1.1.1.1, x.1.1.2) = (v, ρ.app l rc) from x.2.trans hz.symm)
            exact ⟨⟨((x.1.1.1, rc), x), Prod.ext rfl hs.symm⟩,
              Subtype.ext (Subtype.ext (Prod.ext ((congrArg (fun v ↦
                (pushout.inr ψ φ).app l (v, rc)) hv).trans ey) rfl))⟩
        have := Bisimplicial.isWeakEquivalence_homOfLE_of_attach
          (A := SSet.Subcomplex.range (e a)) (B := ⊤) (fun _ _ _ ↦ trivial) ω
          (fun _ _ ↦ trivial) (fun l ⟨⟨y, t⟩, hy⟩ _ ↦ ?_) (fun l z z' _ e' ↦ ?_) hU
        · have hr : IsWeakEquivalence (SSet.Subcomplex.toRange (e a)) :=
            isWeakEquivalence_of_bijective _ fun l ↦
              ⟨fun z z' e' ↦ hinj l (congrArg Subtype.val e'),
                fun ⟨_, z, hz⟩ ↦ ⟨z, Subtype.ext hz⟩⟩
          exact show IsWeakEquivalence (SSet.Subcomplex.toRange (e a) ≫
              SSet.Subcomplex.homOfLE _ ≫ (⊤ : K.Subcomplex).ι) from
            hr.comp (this.comp (isWeakEquivalence_of_isIso _))
        · -- a simplex over the complement of the horn part is new
          change q'.app l y = h.app l (a.app l t) at hy
          by_cases hmem : a.app l t ∈ Set.range ((L.ι ▷ S).app l)
          · obtain ⟨x, hx⟩ := hmem
            exact Or.inr ⟨⟨(y, ⟨(x, t), hx⟩), hy.trans (hwa l ⟨(x, t), hx⟩)⟩, rfl⟩
          · rcases Types.eq_or_eq_of_isPushout (sqRl l) y with ⟨r, rfl⟩ | ⟨z, rfl⟩
            · obtain ⟨x, -, hx⟩ := hBeq l _ _ ((hw l r).symm.trans hy)
              exact absurd ⟨x, hx⟩ hmem
            · refine Or.inl ⟨⟨(z, t), ?_⟩, rfl⟩
              by_contra hne
              exact hmem (mem_range_of_inr_eq_inr (sqBl l) (hy.symm.trans (hq' l z)) (Ne.symm hne))
        · obtain ⟨ey, et⟩ := Prod.mk.inj (congrArg Subtype.val e')
          exact Subtype.ext (Prod.ext ey (Subtype.ext (Prod.ext
            ((mono_iff_injective ((L.ι ▷ S).app l)).1 inferInstance
              (z.1.2.2.trans ((congrArg (a.app l) et).trans z'.1.2.2.symm))) et)))
      refine (he (v ≫ SSet.yonedaEquiv.symm z)).of_comp_left
        (show IsWeakEquivalence (reindex v rfl π ≫ e (SSet.yonedaEquiv.symm z)) from ?_)
      exact (isSharp_whiskerLeft _ ρ (SSet.yonedaEquiv.symm z) v).comp (he _)
  · let pt : ∀ A : SSet.{u}, A ⟶ S := fun A ↦
      { app := fun _ ↦ ↾fun _ ↦ σ }
    refine ⟨lift (𝟙 _) (pt _) ≫ h, ?_⟩
    rw [show σ ≫ j = lift (𝟙 _) (pt L) ≫ c ≫ j from rfl, sqB.w]
    rfl

end Step

end CobordismProgram.Descent
