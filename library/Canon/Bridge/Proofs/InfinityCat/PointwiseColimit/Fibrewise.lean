import Canon.Bridge.Proofs.InfinityCat.PointwiseColimit.Extends
import Canon.Lemmas.CobordismGeneral.Models.FirstVertex.Determined
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.BaseChange

/-!
# Extension of cocones simplex by simplex of a base

For a map `ω : M ⟶ T`, cocones extend from `M₀ ⊆ M` to `M` as soon as, over every simplex of
`T`, they extend from the base change of `M₀` to the base change of `M`. The extensions over the
simplices of a dimension are compatible with given ones on the boundaries, since those over the
boundary exist by induction on the dimension.

## Main results

* `SSet.extendsCocones_of_cells`
* `SSet.ExtendsCocones.of_fibrewise`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {M T X : SSet.{u}} (ω : M ⟶ T) (M₀ : M.Subcomplex) (G : M ⟶ X)

/-- Cocones extend over every simplex of dimension `d` of the base from the base change of `M₀`
and the boundary. -/
def ExtendsCells (d : ℕ) : Prop :=
  ∀ σ : Δ[d] ⟶ T, ExtendsCocones
    (M₀.preimage ((baseChange.complex ω σ).ι ≫ snd _ _) ⊔
      (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).preimage ((baseChange.complex ω σ).ι ≫ fst _ _))
    ((baseChange.complex ω σ).ι ≫ snd _ _ ≫ G)

set_option maxHeartbeats 1000000 in
/-- Over `π : S ⟶ T` cocones extend when a map to `S` that lifts the boundaries of the dimensions
in which they extend over cells has a section. -/
theorem extendsCocones_of_cells {S : SSet.{u}} (π : S ⟶ T)
    (hsec : ∀ {Q : SSet.{u}} (q : Q ⟶ S),
      (∀ d, ExtendsCells ω M₀ G d →
        HasLiftingProperty (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι q) →
      ∃ F : S ⟶ Q, F ≫ q = 𝟙 S) :
    ExtendsCocones (M₀.preimage ((baseChange.complex ω π).ι ≫ snd _ _))
      ((baseChange.complex ω π).ι ≫ snd _ _ ≫ G) := by
  classical
  intro W W' a k k₀ k₁
  let N : (S ⊗ M).Subcomplex := baseChange.complex ω π
  let A : (N : SSet.{u}).Subcomplex := M₀.preimage (N.ι ≫ snd _ _)
  let ω' : ((N : SSet.{u}) ⊗ W) ⊗ Δ[1] ⟶ S := fst _ _ ≫ fst _ _ ≫ N.ι ≫ fst _ _
  let D : ((N : SSet.{u}) ⊗ W).Subcomplex := A.unionProd W'
  let C : (((N : SSet.{u}) ⊗ W) ⊗ Δ[1]).Subcomplex := D.unionProd ∂Δ[1]
  have hC := Subcomplex.unionProd.isPushout D (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let f : (C : SSet.{u}) ⟶ X := hC.desc (coconeEnds (N.ι ≫ snd _ _ ≫ G) a) k
    (coconeEnds_compat D (N.ι ≫ snd _ _ ≫ G) a k k₀ k₁)
  have fk : ∀ {m} (z : (D : SSet.{u}).obj m) (e : (Δ[1] : SSet.{u}).obj m) (hz),
      f.app m ⟨(z.1, e), hz⟩ = k.app m (z, e) := fun {m} z e _ ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (hC.inr_desc _ _ _) m)
      ((z, e) : ((D : SSet.{u}) ⊗ Δ[1]).obj m)
  have fe : ∀ {m} (p : (((N : SSet.{u}) ⊗ W) ⊗ Δ[1]).obj m) (hp)
      (he : p.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m), f.app m ⟨p, hp⟩ =
        if stdSimplex.asOrderHom p.2 0 = 0 then G.app m p.1.1.1.2 else a.app m p.1.2 :=
    fun {m} p _ he ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (hC.inl_desc _ _ _) m)
      ((p.1, ⟨p.2, he⟩) : (((N : SSet.{u}) ⊗ W) ⊗ (∂Δ[1] : SSet.{u})).obj m)
  -- the values that restrict to the prescribed ones
  let Q : (dependentProduct ω' X).Subcomplex :=
    { obj := fun m ↦ {s : DependentSimplex ω' X m | ∀ {l} (θ : m ⟶ l) (z) (h) (hz : z ∈ C.obj l),
        s.value θ z h = f.app l ⟨z, hz⟩}
      map := fun {m m'} φ s hs l θ z h hz ↦
        hs (φ ≫ θ) z ((S.map_comp_apply φ θ s.base).trans h) hz }
  let q : (Q : SSet.{u}) ⟶ S := Q.ι ≫ dependentProduct.proj
  obtain ⟨F, hF⟩ := hsec q fun d hd ↦ by
    refine ⟨fun {b τ} sq ↦ ?_⟩
    let σ : Δ[d] ⟶ T := τ ≫ π
    let N' : ((Δ[d] : SSet.{u}) ⊗ M).Subcomplex := baseChange.complex ω σ
    let ψ : (N' : SSet.{u}) ⟶ (N : SSet.{u}) :=
      Subcomplex.lift (lift (N'.ι ≫ fst _ _ ≫ τ) (N'.ι ≫ snd _ _)) (by
        rintro m - ⟨⟨y, hy⟩, rfl⟩
        exact hy)
    have hb : (b ≫ Q.ι) ≫ dependentProduct.proj = ∂Δ[d].ι ≫ τ :=
      (Category.assoc _ _ _).trans sq.w
    let V := dependentProduct.uncurry (ω := ω') (∂Δ[d].ι ≫ τ) (b ≫ Q.ι) hb
    have hV : ∀ {m} (x : (baseChange.complex ω' (∂Δ[d].ι ≫ τ) : SSet.{u}).obj m)
        (hx : x.1.2 ∈ C.obj m), V.app m x = f.app m ⟨x.1.2, hx⟩ := fun {m} x hx ↦
      (b.app m x.1.1).2 (𝟙 m) x.1.2 _ hx
    let U : (N' : SSet.{u}).Subcomplex := M₀.preimage (N'.ι ≫ snd _ _) ⊔
      (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).preimage (N'.ι ≫ fst _ _)
    let v : ∀ {m}, ((U.unionProd W' : SSet.{u}) ⊗ Δ[1]).obj m → X.obj m := fun {m} z ↦
      if h : z.1.1.1.1.1 ∈ (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).obj m then
        V.app m ⟨(⟨_, h⟩, ((ψ.app m z.1.1.1, z.1.1.2), z.2)), rfl⟩
      else f.app m ⟨((ψ.app m z.1.1.1, z.1.1.2), z.2), by
        rcases z.1.2 with ⟨-, hw⟩ | ⟨hy | hy, -⟩
        exacts [Or.inr ⟨Or.inl ⟨trivial, hw⟩, trivial⟩, Or.inr ⟨Or.inr ⟨hy, trivial⟩, trivial⟩,
          absurd hy h]⟩
    have hv : ∀ {m} (z : ((U.unionProd W' : SSet.{u}) ⊗ Δ[1]).obj m) (hz),
        v z = f.app m ⟨((ψ.app m z.1.1.1, z.1.1.2), z.2), hz⟩ := fun {m} z hz ↦ by
      by_cases h : z.1.1.1.1.1 ∈ (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).obj m
      · exact (dif_pos h).trans (hV _ hz)
      · exact dif_neg h
    let k' : (U.unionProd W' : SSet.{u}) ⊗ Δ[1] ⟶ X :=
      { app := fun m ↦ ↾v
        naturality := fun m m' θ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
          show v (((U.unionProd W' : SSet.{u}) ⊗ Δ[1]).map θ z) = X.map θ (v z)
          let y := z.1.1.1
          have hy : ψ.app m' ((N' : SSet.{u}).map θ y) = (N : SSet.{u}).map θ (ψ.app m y) :=
            NatTrans.naturality_apply ψ θ y
          by_cases h : y.1.1 ∈ (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).obj m
          · let x : (baseChange.complex ω' (∂Δ[d].ι ≫ τ) : SSet.{u}).obj m :=
              ⟨(⟨_, h⟩, ((ψ.app m y, z.1.1.2), z.2)), rfl⟩
            refine ((dif_pos ((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).map θ h)).trans ?_).trans
              ((NatTrans.naturality_apply V θ x).trans
                (congrArg (X.map θ) (show v z = _ from dif_pos h).symm))
            exact congrArg (V.app m') (Subtype.ext (Prod.ext (Subtype.ext rfl)
              (Prod.ext (Prod.ext hy rfl) rfl)))
          · have hz : (((ψ.app m y, z.1.1.2), z.2) :
                (((N : SSet.{u}) ⊗ W) ⊗ Δ[1]).obj m) ∈ C.obj m := by
              rcases z.1.2 with ⟨-, hw⟩ | ⟨hy | hy, -⟩
              exacts [Or.inr ⟨Or.inl ⟨trivial, hw⟩, trivial⟩,
                Or.inr ⟨Or.inr ⟨hy, trivial⟩, trivial⟩, absurd hy h]
            refine Eq.trans ?_ (congrArg (X.map θ) (hv z hz).symm)
            refine Eq.trans ?_ (NatTrans.naturality_apply f θ (⟨_, hz⟩ : (C : SSet.{u}).obj m))
            refine (hv _ ?_).trans
              (congrArg (f.app m') (Subtype.ext (Prod.ext (Prod.ext hy rfl) rfl)))
            refine (congrArg
              (fun n ↦ ((n, W.map θ z.1.1.2), (Δ[1] : SSet.{u}).map θ z.2) ∈ C.obj m')
              hy).mpr (C.map θ hz) }
    obtain ⟨L, L₀, L₁, hL⟩ := hd σ W' a k'
      (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
        have he : (ι₀.app m z).2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m :=
          (mem_boundary_one_iff _).2 (Or.inl fun _ ↦ rfl)
        exact (hv _ (Or.inl ⟨trivial, he⟩)).trans ((fe _ _ he).trans (if_pos rfl)))
      (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
        have he : (ι₁.app m z).2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m :=
          (mem_boundary_one_iff _).2 (Or.inr fun _ ↦ rfl)
        exact (hv _ (Or.inl ⟨trivial, he⟩)).trans
          ((fe _ _ he).trans (if_neg (show ¬ (1 : Fin 2) = 0 by decide))))
    let Y : ((Δ[d] : SSet.{u}) ⊗ (((N : SSet.{u}) ⊗ W) ⊗ Δ[1])).Subcomplex :=
      baseChange.complex ω' τ
    let r : (Y : SSet.{u}) ⟶ ((N' : SSet.{u}) ⊗ W) ⊗ Δ[1] :=
      lift (lift (Subcomplex.lift
          (lift (Y.ι ≫ fst _ _) (Y.ι ≫ snd _ _ ≫ fst _ _ ≫ fst _ _ ≫ N.ι ≫ snd _ _)) (by
            rintro m - ⟨⟨⟨s, ⟨⟨n, hn⟩, w⟩, e⟩, hs⟩, rfl⟩
            exact (congrArg (π.app m) hs).trans hn))
          (Y.ι ≫ snd _ _ ≫ fst _ _ ≫ snd _ _))
        (Y.ι ≫ snd _ _ ≫ snd _ _)
    have hr : ∀ {m} (y : (Y : SSet.{u}).obj m), ψ.app m (r.app m y).1.1 = y.1.2.1.1 :=
      fun {m} y ↦ Subtype.ext (Prod.ext y.2 rfl)
    have hmem : ∀ {m} (y : (Y : SSet.{u}).obj m) (hy : y.1.2 ∈ C.obj m),
        (r ≫ L).app m y = f.app m ⟨y.1.2, hy⟩ := fun {m} y hy ↦ by
      have hy' := hy
      rcases hy with ⟨-, he⟩ | ⟨hD, -⟩
      · refine Eq.trans ?_ (fe _ hy' he).symm
        rcases (mem_boundary_one_iff _).1 he with he' | he'
        · refine Eq.trans ?_ (if_pos (he' 0)).symm
          exact (app_end_zero L (r.app m y).1 he').trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app L₀ m) (r.app m y).1)
        · refine Eq.trans ?_ (if_neg (by rw [he' 0]; decide)).symm
          exact (app_end_one L (r.app m y).1 he').trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app L₁ m) (r.app m y).1)
      · have hz : (r.app m y).1 ∈ (U.unionProd W').obj m := by
          rcases hD with ⟨-, hw⟩ | ⟨hA, -⟩
          exacts [Or.inl ⟨trivial, hw⟩, Or.inr ⟨Or.inl hA, trivial⟩]
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hL m)
          ((⟨_, hz⟩, (r.app m y).2) : ((U.unionProd W' : SSet.{u}) ⊗ Δ[1]).obj m)).trans ?_
        refine (hv _ ?_).trans
          (congrArg (f.app m) (Subtype.ext (Prod.ext (Prod.ext (hr y) rfl) rfl)))
        exact (congrArg (fun n ↦ ((n, y.1.2.1.2), y.1.2.2) ∈ C.obj m) (hr y)).mpr hy'
    let Φ : Δ[d] ⟶ (Q : SSet.{u}) := Subcomplex.lift (dependentProduct.curry τ (r ≫ L)) (by
      rintro m - ⟨s, rfl⟩ l θ z h hz
      exact hmem (⟨((Δ[d] : SSet.{u}).map θ s, z),
        (baseChange.mem_complex ω').2 ((NatTrans.naturality_apply τ θ s).trans h)⟩ :
          (Y : SSet.{u}).obj l) hz)
    refine ⟨⟨⟨Φ, (cancel_mono Q.ι).1 ?_, rfl⟩⟩⟩
    show ∂Δ[d].ι ≫ dependentProduct.curry τ (r ≫ L) = b ≫ Q.ι
    rw [dependentProduct.comp_curry _ rfl,
      ← dependentProduct.curry_uncurry (∂Δ[d].ι ≫ τ) (b ≫ Q.ι) hb]
    refine congrArg _ (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    obtain ⟨⟨⟨s, hs⟩, z⟩, hz⟩ := x
    let y : (Y : SSet.{u}).obj m := ⟨(s, z), hz⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hL m)
      ((⟨(r.app m y).1, Or.inr ⟨Or.inr hs, trivial⟩⟩, (r.app m y).2) :
        ((U.unionProd W' : SSet.{u}) ⊗ Δ[1]).obj m)).trans ?_
    exact (dif_pos hs).trans
      (congrArg (V.app m) (Subtype.ext (Prod.ext rfl (Prod.ext (Prod.ext (hr y) rfl) rfl))))
  -- read the section
  have hF' : (F ≫ Q.ι) ≫ dependentProduct.proj = 𝟙 S := (Category.assoc _ _ _).trans hF
  let Z := baseChange.complex ω' (𝟙 S)
  let G' : ((N : SSet.{u}) ⊗ W) ⊗ Δ[1] ⟶ X :=
    Subcomplex.lift (lift ω' (𝟙 _)) (show _ ≤ Z by
      rintro m - ⟨z, rfl⟩
      rfl) ≫ dependentProduct.uncurry (𝟙 S) (F ≫ Q.ι) hF'
  have hG' : ∀ {m} (z : (((N : SSet.{u}) ⊗ W) ⊗ Δ[1]).obj m) (hz : z ∈ C.obj m),
      G'.app m z = f.app m ⟨z, hz⟩ := fun {m} z hz ↦
    (F.app m (ω'.app m z)).2 (𝟙 m) z _ hz
  refine ⟨G', ?_, ?_, ?_⟩
  all_goals refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  · have he : (ι₀.app m z).2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m :=
      (mem_boundary_one_iff _).2 (Or.inl fun _ ↦ rfl)
    exact (hG' _ (Or.inl ⟨trivial, he⟩)).trans ((fe _ _ he).trans (if_pos rfl))
  · have he : (ι₁.app m z).2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m :=
      (mem_boundary_one_iff _).2 (Or.inr fun _ ↦ rfl)
    exact (hG' _ (Or.inl ⟨trivial, he⟩)).trans
      ((fe _ _ he).trans (if_neg (show ¬ (1 : Fin 2) = 0 by decide)))
  · exact (hG' (z.1.1, z.2) (Or.inr ⟨z.1.2, trivial⟩)).trans (fk z.1 z.2 _)

variable [Quasicategory X]

/-- Cocones extend from `M₀` to `M` when over every simplex of the base they extend from the base
change of `M₀`. -/
theorem ExtendsCocones.of_fibrewise
    (h : ∀ (d : ℕ) (σ : Δ[d] ⟶ T), ExtendsCocones
      (M₀.preimage ((baseChange.complex ω σ).ι ≫ snd _ _))
      ((baseChange.complex ω σ).ι ≫ snd _ _ ≫ G)) :
    ExtendsCocones M₀ G := by
  have hcells : ∀ d, ExtendsCells ω M₀ G d := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro σ
      let N' : ((Δ[d] : SSet.{u}) ⊗ M).Subcomplex := baseChange.complex ω σ
      let A := M₀.preimage (N'.ι ≫ snd _ _)
      let U := A ⊔ (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).preimage (N'.ι ≫ fst _ _)
      let i : (baseChange.complex ω (∂Δ[d].ι ≫ σ) : SSet.{u}) ⟶ (U : SSet.{u}) :=
        Subcomplex.lift (baseChange.map ω ∂Δ[d].ι rfl) (by
          rintro m - ⟨y, rfl⟩
          exact Or.inr y.1.1.2)
      have : Mono i := by
        have : ∀ m, Mono (i.app m) := fun m ↦ (mono_iff_injective _).2 fun y y' e ↦
          Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun z ↦ z.1.1.1) e))
            (congrArg (fun z ↦ z.1.1.2) e))
        exact NatTrans.mono_of_mono_app _
      intro W
      refine ExtendsCocones.of_le (A := A) (U := U) le_sup_left (h d σ) ?_
      intro W'
      refine ExtendsCocones.of_mono_cover (i := i) (A := A.preimage U.ι) (fun {m} x ↦ ?_) ?_
      · rcases x.2 with hx | hx
        · exact Or.inl hx
        · exact Or.inr ⟨⟨(⟨x.1.1.1, hx⟩, x.1.1.2), x.1.2⟩, rfl⟩
      · exact extendsCocones_of_cells ω M₀ G _ fun {Q} q hq ↦
          CobordismGeneral.Determined.exists_lift_of_dimension q (fun l hl ↦ hq l (ih l hl)) _ (𝟙 _)
  let i : (baseChange.complex ω (𝟙 T) : SSet.{u}) ⟶ M := (baseChange.complex ω (𝟙 T)).ι ≫ snd _ _
  have : Mono i := by
    have : ∀ m, Mono (i.app m) := fun m ↦ (mono_iff_injective _).2 fun y y' e ↦
      Subtype.ext (Prod.ext (y.2.trans ((congrArg (ω.app m) e).trans y'.2.symm)) e)
    exact NatTrans.mono_of_mono_app _
  intro W
  refine ExtendsCocones.of_mono_cover (i := i) (A := M₀) (G := G)
    (fun {m} x ↦ Or.inr ⟨⟨(ω.app m x, x), rfl⟩, rfl⟩) ?_
  exact extendsCocones_of_cells ω M₀ G _ fun {Q} q hq ↦ by
    have hq' : (MorphismProperty.monomorphisms SSet.{u}).rlp q := by
      rw [rlp_monomorphisms]
      rintro _ _ _ ⟨n⟩
      exact hq n (hcells n)
    have := hq' (⊥ : T.Subcomplex).ι (inferInstanceAs (Mono _))
    have sq : CommSq (Subcomplex.isInitialBot.to _) (⊥ : T.Subcomplex).ι q (𝟙 T) :=
      ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_right⟩

end SSet
