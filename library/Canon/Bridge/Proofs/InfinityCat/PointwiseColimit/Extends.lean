import Canon.Lemmas.SSet.EdgeExtension.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeVertices
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InvertibleHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Deformation

/-!
# Extension of cocones from an intermediate subcomplex

If cocones under a diagram extend from a subcomplex `A` to the whole and from `A` to a larger
subcomplex `U`, they extend from `U` to the whole: an extension from `A` agrees on `U` with the
given cocone up to a homotopy constant at the cone points, along which it is moved.

## Main results

* `SSet.ExtendsCocones.of_le`
* `SSet.ExtendsCocones.trans`
* `SSet.ExtendsCocones.of_deformation`
* `SSet.ExtendsCocones.of_mono_cover`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {B X : SSet.{u}}

/-- If cocones extend from `A` to the whole and from `A` to `U ⊇ A`, they extend from `U`. -/
theorem ExtendsCocones.of_le [Quasicategory X] {A U : B.Subcomplex} {G : B ⟶ X} (hAU : A ≤ U)
    (hB : ExtendsCocones A G) (hU : ExtendsCocones (A.preimage U.ι) (U.ι ≫ G)) :
    ExtendsCocones U G := by
  classical
  intro W W' a k k₀ k₁
  have hle : A.unionProd W' ≤ U.unionProd W' := by
    rintro m z (⟨-, hw⟩ | ⟨hz, -⟩)
    exacts [Or.inl ⟨trivial, hw⟩, Or.inr ⟨hAU m hz, trivial⟩]
  -- the extension from the smaller subcomplex
  obtain ⟨L, L₀, L₁, hL⟩ := hB W' a (Subcomplex.homOfLE hle ▷ Δ[1] ≫ k)
    (by rw [ι₀_comp_assoc, k₀]; rfl) (by rw [ι₁_comp_assoc, k₁]; rfl)
  have hLk : ∀ {m} (z : (B ⊗ W).obj m) (hz : z ∈ (A.unionProd W').obj m)
      (e : (Δ[1] : SSet.{u}).obj m), L.app m (z, e) = k.app m (⟨z, hle m hz⟩, e) :=
    fun {m} z hz e ↦ ConcreteCategory.congr_hom (NatTrans.congr_app hL m)
      ((⟨z, hz⟩, e) : ((A.unionProd W' : SSet.{u}) ⊗ Δ[1]).obj m)
  -- on the larger one the two cocones are the ends of a family
  let W₂ : (W ⊗ Δ[1]).Subcomplex := W'.unionProd ∂Δ[1]
  let A' : (U : SSet.{u}).Subcomplex := A.preimage U.ι
  let v : ∀ {m}, ((A'.unionProd W₂ : SSet.{u}) ⊗ Δ[1]).obj m → X.obj m := fun {m} z ↦
    if ∀ i, stdSimplex.asOrderHom z.1.1.2.2 i = 0 then
      k.app m (⟨(z.1.1.1.1, z.1.1.2.1), Or.inr ⟨z.1.1.1.2, trivial⟩⟩, z.2)
    else L.app m ((z.1.1.1.1, z.1.1.2.1), z.2)
  let k' : (A'.unionProd W₂ : SSet.{u}) ⊗ Δ[1] ⟶ X :=
    { app := fun m ↦ ↾v
      naturality := fun m m' θ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
        obtain ⟨⟨⟨x, w, s⟩, hz⟩, e⟩ := z
        show v (((A'.unionProd W₂ : SSet.{u}) ⊗ Δ[1]).map θ (⟨(x, w, s), hz⟩, e)) =
          X.map θ (v (⟨(x, w, s), hz⟩, e))
        by_cases h : ∀ i, stdSimplex.asOrderHom s i = 0
        · have h' : ∀ i, stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map θ s) i = 0 :=
            fun i ↦ h (θ.unop.toOrderHom i)
          exact (if_pos h').trans ((NatTrans.naturality_apply k θ
            ((⟨(x.1, w), Or.inr ⟨x.2, trivial⟩⟩, e) :
              ((U.unionProd W' : SSet.{u}) ⊗ Δ[1]).obj m)).trans
              (congrArg (X.map θ) (if_pos h).symm))
        · by_cases h' : ∀ i, stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map θ s) i = 0
          · have hmem : (x.1, w) ∈ (A.unionProd W').obj m := by
              rcases hz with ⟨-, ⟨-, hs⟩ | ⟨hw, -⟩⟩ | ⟨hx, -⟩
              · rcases (mem_boundary_one_iff s).1 hs with hs | hs
                · exact absurd hs h
                · exact absurd ((hs (θ.unop.toOrderHom 0)).symm.trans (h' 0)) (by decide)
              · exact Or.inl ⟨trivial, hw⟩
              · exact Or.inr ⟨hx, trivial⟩
            refine (if_pos h').trans ((NatTrans.naturality_apply k θ
              ((⟨(x.1, w), hle m hmem⟩, e) :
                ((U.unionProd W' : SSet.{u}) ⊗ Δ[1]).obj m)).trans
                (congrArg (X.map θ) ?_))
            exact (hLk _ hmem e).symm.trans (if_neg h).symm
          · exact (if_neg h').trans ((NatTrans.naturality_apply L θ
              (((x.1, w), e) : ((B ⊗ W) ⊗ Δ[1]).obj m)).trans
              (congrArg (X.map θ) (if_neg h).symm)) }
  obtain ⟨H, H₀, H₁, hH⟩ := hU W₂ (fst _ _ ≫ a) k'
    (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x, w, s⟩, hz⟩ ↦ by
      show v (ι₀.app m ⟨(x, w, s), hz⟩) = G.app m x.1
      by_cases h : ∀ i, stdSimplex.asOrderHom s i = 0
      · exact (if_pos h).trans (ConcreteCategory.congr_hom (NatTrans.congr_app k₀ m)
          (⟨(x.1, w), Or.inr ⟨x.2, trivial⟩⟩ : (U.unionProd W' : SSet.{u}).obj m))
      · exact (if_neg h).trans (ConcreteCategory.congr_hom (NatTrans.congr_app L₀ m)
          ((x.1, w) : (B ⊗ W).obj m)))
    (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x, w, s⟩, hz⟩ ↦ by
      show v (ι₁.app m ⟨(x, w, s), hz⟩) = a.app m w
      by_cases h : ∀ i, stdSimplex.asOrderHom s i = 0
      · exact (if_pos h).trans (ConcreteCategory.congr_hom (NatTrans.congr_app k₁ m)
          (⟨(x.1, w), Or.inr ⟨x.2, trivial⟩⟩ : (U.unionProd W' : SSet.{u}).obj m))
      · exact (if_neg h).trans (ConcreteCategory.congr_hom (NatTrans.congr_app L₁ m)
          ((x.1, w) : (B ⊗ W).obj m)))
  have hHv : ∀ {m} (x : (U : SSet.{u}).obj m) (y : (W ⊗ Δ[1]).obj m)
      (hy : (x, y) ∈ (A'.unionProd W₂).obj m) (e : (Δ[1] : SSet.{u}).obj m),
      H.app m ((x, y), e) = v (⟨(x, y), hy⟩, e) :=
    fun {m} x y hy e ↦ ConcreteCategory.congr_hom (NatTrans.congr_app hH m)
      ((⟨(x, y), hy⟩, e) : ((A'.unionProd W₂ : SSet.{u}) ⊗ Δ[1]).obj m)
  -- move the extension along it
  let A₀ : ((B ⊗ W) ⊗ Δ[1]).Subcomplex := (U.unionProd W').unionProd ∂Δ[1]
  let γ : ∀ {m}, (Δ[1] ⊗ ((B ⊗ W) ⊗ Δ[1]) : SSet.{u}).obj m → X.obj m := fun {m} z ↦
    if hx : z.2.1.1 ∈ U.obj m then H.app m ((⟨z.2.1.1, hx⟩, (z.2.1.2, z.1)), z.2.2)
    else L.app m z.2
  let g : (Subcomplex.unionProd Λ[1, 1] A₀ : SSet.{u}) ⟶ X :=
    { app := fun m ↦ ↾fun z ↦ γ z.1
      naturality := fun m m' θ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
        obtain ⟨⟨s, ⟨x, w⟩, e⟩, hz⟩ := z
        show γ ((Δ[1] ⊗ ((B ⊗ W) ⊗ Δ[1]) : SSet.{u}).map θ (s, (x, w), e)) =
          X.map θ (γ (s, (x, w), e))
        by_cases hx : x ∈ U.obj m
        · have hx' : B.map θ x ∈ U.obj m' := U.map θ hx
          exact (dif_pos hx').trans ((NatTrans.naturality_apply H θ
            (((⟨x, hx⟩, (w, s)), e) : (((U : SSet.{u}) ⊗ (W ⊗ Δ[1])) ⊗ Δ[1]).obj m)).trans
              (congrArg (X.map θ) (show γ (s, (x, w), e) = _ from dif_pos hx).symm))
        · refine Eq.trans ?_ (congrArg (X.map θ) (dif_neg hx).symm)
          refine Eq.trans ?_ (NatTrans.naturality_apply L θ
            (((x, w), e) : ((B ⊗ W) ⊗ Δ[1]).obj m))
          by_cases hx' : B.map θ x ∈ U.obj m'
          swap
          · exact dif_neg hx'
          refine (dif_pos hx').trans ?_
          let x' : (U : SSet.{u}).obj m' := ⟨B.map θ x, hx'⟩
          let w' := W.map θ w
          let s' := (Δ[1] : SSet.{u}).map θ s
          let e' := (Δ[1] : SSet.{u}).map θ e
          show H.app m' ((x', (w', s')), e') = L.app m' ((x'.1, w'), e')
          rcases hz with ⟨-, ⟨-, he⟩ | ⟨⟨-, hw⟩ | ⟨hU', -⟩, -⟩⟩ | ⟨hs, -⟩
          · rcases (mem_boundary_one_iff e).1 he with he | he
            · have he' : ∀ i, stdSimplex.asOrderHom e' i = 0 := fun i ↦ he (θ.unop.toOrderHom i)
              exact ((app_end_zero H _ he').trans
                (ConcreteCategory.congr_hom (NatTrans.congr_app H₀ m')
                  ((x', (w', s')) : ((U : SSet.{u}) ⊗ (W ⊗ Δ[1])).obj m'))).trans
                ((app_end_zero L _ he').trans (ConcreteCategory.congr_hom
                  (NatTrans.congr_app L₀ m') ((x'.1, w') : (B ⊗ W).obj m'))).symm
            · have he' : ∀ i, stdSimplex.asOrderHom e' i = 1 := fun i ↦ he (θ.unop.toOrderHom i)
              exact ((app_end_one H _ he').trans
                (ConcreteCategory.congr_hom (NatTrans.congr_app H₁ m')
                  ((x', (w', s')) : ((U : SSet.{u}) ⊗ (W ⊗ Δ[1])).obj m'))).trans
                ((app_end_one L _ he').trans (ConcreteCategory.congr_hom
                  (NatTrans.congr_app L₁ m') ((x'.1, w') : (B ⊗ W).obj m'))).symm
          · have hw' : w' ∈ W'.obj m' := W'.map θ hw
            refine (hHv x' (w', s') (Or.inl ⟨trivial, Or.inr ⟨hw', trivial⟩⟩) e').trans ?_
            by_cases h : ∀ i, stdSimplex.asOrderHom s' i = 0
            · exact (if_pos h).trans (hLk (x'.1, w') (Or.inl ⟨trivial, hw'⟩) e').symm
            · exact if_neg h
          · exact absurd hU' hx
          · have hs' : ∀ i, stdSimplex.asOrderHom s' i = 1 := fun i ↦ by
              obtain rfl : s = stdSimplex.const 1 1 m :=
                Canon.RelativeExtension.eq_of_mem_horn_last hs
              rfl
            refine (hHv x' (w', s')
              (Or.inl ⟨trivial, Or.inl ⟨trivial, (mem_boundary_one_iff s').2 (Or.inr hs')⟩⟩)
              e').trans ?_
            exact if_neg fun h ↦ absurd ((h 0).symm.trans (hs' 0)) (by decide) }
  have hA₀ : ∀ y : ((B ⊗ W) ⊗ Δ[1]) _⦋0⦌, y ∈ A₀.obj (op ⦋0⦌) := fun y ↦
    Or.inl ⟨trivial, by rw [boundary_obj_eq_univ 0 1]; trivial⟩
  obtain ⟨φ, hφ⟩ := EdgeExtension.exists_extension hA₀ g fun n b _ hb x _ _ hx ↦ by
    have hlast : stdSimplex.asOrderHom b.2 (Fin.last (n + 1)) = 1 := by
      by_contra h
      refine hb (Or.inl ⟨trivial, (mem_boundary_one_iff b.2).2 (Or.inl fun i ↦ ?_)⟩)
      have h₀ : stdSimplex.asOrderHom b.2 (Fin.last (n + 1)) = 0 :=
        by_contra fun h₀ ↦ h (Fin.eq_one_of_ne_zero _ h₀)
      exact Fin.le_zero_iff.1 (((stdSimplex.asOrderHom b.2).monotone (Fin.le_last i)).trans h₀.le)
    have he : ∀ i, stdSimplex.asOrderHom x.1.2.2 i = 1 := fun i ↦ by
      rw [hx]
      exact hlast
    obtain ⟨⟨s, ⟨xb, w⟩, e⟩, hxmem⟩ := x
    replace hx : ((xb, w), e) =
        ((B ⊗ W) ⊗ Δ[1]).map (SimplexCategory.const ⦋1⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b := hx
    have hval : γ (s, (xb, w), e) = a.app _ w := by
      by_cases hxU : xb ∈ U.obj (op ⦋1⦌)
      · exact (dif_pos hxU).trans
          ((app_end_one H ((⟨xb, hxU⟩, (w, s)) : ((U : SSet.{u}) ⊗ (W ⊗ Δ[1])) _⦋1⦌) he).trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app H₁ _)
              ((⟨xb, hxU⟩, (w, s)) : ((U : SSet.{u}) ⊗ (W ⊗ Δ[1])) _⦋1⦌)))
      · exact (dif_neg hxU).trans ((app_end_one L ((xb, w) : (B ⊗ W) _⦋1⦌) he).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app L₁ _) ((xb, w) : (B ⊗ W) _⦋1⦌)))
    let w₀ : W _⦋0⦌ :=
      W.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b.1.2
    have hw : w = W.σ 0 w₀ := by
      refine (congrArg (fun y ↦ y.1.2) hx).trans ?_
      show W.map _ b.1.2 = W.map _ (W.map _ b.1.2)
      rw [← Functor.map_comp_apply]
      exact congrArg (fun θ ↦ W.map θ b.1.2) (Quiver.Hom.unop_inj
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))))
    refine isEquivalenceEdge_of_edge_eq ?_ (isEquivalenceEdge_σ (a.app _ w₀))
    show X.σ 0 (a.app _ w₀) = γ (s, (xb, w), e)
    rw [hval, hw]
    exact (NatTrans.naturality_apply a _ _).symm
  refine ⟨lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ φ, ?_, ?_, ?_⟩
  all_goals refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  · let y := (ι₀ : B ⊗ W ⟶ _).app m z
    have hy : y ∈ A₀.obj m :=
      Or.inl ⟨trivial, (mem_boundary_one_iff y.2).2 (Or.inl fun _ ↦ rfl)⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hφ m)
      (⟨((const (stdSimplex.obj₀Equiv.symm 0) : (B ⊗ W) ⊗ Δ[1] ⟶ Δ[1]).app m y, y),
        Or.inl ⟨trivial, hy⟩⟩ : (Subcomplex.unionProd Λ[1, 1] A₀ : SSet.{u}).obj m)).trans ?_
    show γ (_, y) = G.app m z.1
    by_cases hx : z.1 ∈ U.obj m
    · exact (dif_pos hx).trans ((app_end_zero H _ fun _ ↦ rfl).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app H₀ m) _))
    · exact (dif_neg hx).trans (ConcreteCategory.congr_hom (NatTrans.congr_app L₀ m) z)
  · let y := (ι₁ : B ⊗ W ⟶ _).app m z
    have hy : y ∈ A₀.obj m :=
      Or.inl ⟨trivial, (mem_boundary_one_iff y.2).2 (Or.inr fun _ ↦ rfl)⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hφ m)
      (⟨((const (stdSimplex.obj₀Equiv.symm 0) : (B ⊗ W) ⊗ Δ[1] ⟶ Δ[1]).app m y, y),
        Or.inl ⟨trivial, hy⟩⟩ : (Subcomplex.unionProd Λ[1, 1] A₀ : SSet.{u}).obj m)).trans ?_
    show γ (_, y) = a.app m z.2
    by_cases hx : z.1 ∈ U.obj m
    · exact (dif_pos hx).trans ((app_end_one H _ fun _ ↦ rfl).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app H₁ m) _))
    · exact (dif_neg hx).trans (ConcreteCategory.congr_hom (NatTrans.congr_app L₁ m) z)
  · obtain ⟨⟨⟨x, w⟩, hz⟩, e⟩ := z
    let s := (const (stdSimplex.obj₀Equiv.symm 0) : (B ⊗ W) ⊗ Δ[1] ⟶ Δ[1]).app m ((x, w), e)
    have hy : (((x, w), e) : ((B ⊗ W) ⊗ Δ[1]).obj m) ∈ A₀.obj m := Or.inr ⟨hz, trivial⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hφ m)
      (⟨(s, ((x, w), e)), Or.inl ⟨trivial, hy⟩⟩ :
        (Subcomplex.unionProd Λ[1, 1] A₀ : SSet.{u}).obj m)).trans ?_
    show γ (s, (x, w), e) = k.app m (⟨(x, w), hz⟩, e)
    have hs : ∀ i, stdSimplex.asOrderHom s i = 0 := fun _ ↦ rfl
    by_cases hx : x ∈ U.obj m
    · refine (dif_pos hx).trans ((hHv ⟨x, hx⟩ (w, s)
        (Or.inl ⟨trivial, Or.inl ⟨trivial, (mem_boundary_one_iff s).2 (Or.inl hs)⟩⟩) e).trans ?_)
      exact if_pos hs
    · refine (dif_neg hx).trans (hLk _ ?_ e)
      rcases hz with ⟨-, hw⟩ | ⟨hxU, -⟩
      exacts [Or.inl ⟨trivial, hw⟩, absurd hxU hx]

/-- Cocones extend from `A` to the whole if they extend from the preimage of `A` to the source of
an inclusion whose image covers, with `A`, the whole. -/
theorem ExtendsCocones.of_mono_cover {B' : SSet.{u}} {i : B' ⟶ B} [Mono i] {A : B.Subcomplex}
    {G : B ⟶ X} (hcov : ∀ {m} (x : B.obj m), x ∈ A.obj m ∨ ∃ y, i.app m y = x)
    (h : ExtendsCocones (A.preimage i) (i ≫ G)) : ExtendsCocones A G := by
  classical
  intro W W' a k k₀ k₁
  have hinj : ∀ m, Function.Injective (i.app m) :=
    fun m ↦ (mono_iff_injective _).1 inferInstance
  let j : ((A.preimage i).unionProd W' : SSet.{u}) ⟶ (A.unionProd W' : SSet.{u}) :=
    Subcomplex.lift (((A.preimage i).unionProd W').ι ≫ i ▷ W) (by
      rintro m - ⟨⟨⟨y, w⟩, hz⟩, rfl⟩
      rcases hz with ⟨-, hw⟩ | ⟨hy, -⟩
      exacts [Or.inl ⟨trivial, hw⟩, Or.inr ⟨hy, trivial⟩])
  obtain ⟨H, H₀, H₁, hH⟩ := h W' a (j ▷ Δ[1] ≫ k) (by rw [ι₀_comp_assoc, k₀]; rfl)
    (by rw [ι₁_comp_assoc, k₁]; rfl)
  have hHk : ∀ {m} (y : (B' ⊗ W).obj m) (hy : y ∈ ((A.preimage i).unionProd W').obj m)
      (e : (Δ[1] : SSet.{u}).obj m), H.app m (y, e) = k.app m (j.app m ⟨y, hy⟩, e) :=
    fun {m} y hy e ↦ ConcreteCategory.congr_hom (NatTrans.congr_app hH m)
      ((⟨y, hy⟩, e) : (((A.preimage i).unionProd W' : SSet.{u}) ⊗ Δ[1]).obj m)
  let γ : ∀ {m}, ((B ⊗ W) ⊗ Δ[1]).obj m → X.obj m := fun {m} z ↦
    if hx : z.1.1 ∈ A.obj m then k.app m (⟨z.1, Or.inr ⟨hx, trivial⟩⟩, z.2)
    else H.app m ((((hcov z.1.1).resolve_left hx).choose, z.1.2), z.2)
  have hγ : ∀ {m} (y : B'.obj m) (w : W.obj m) (e : (Δ[1] : SSet.{u}).obj m),
      γ ((i.app m y, w), e) = H.app m ((y, w), e) := by
    intro m y w e
    by_cases hx : i.app m y ∈ A.obj m
    · exact (dif_pos hx).trans (hHk (y, w) (Or.inr ⟨hx, trivial⟩) e).symm
    · refine (dif_neg hx).trans (congrArg (fun y ↦ H.app m ((y, w), e)) (hinj m ?_))
      exact ((hcov (i.app m y)).resolve_left hx).choose_spec
  refine ⟨{ app := fun m ↦ ↾γ
            naturality := fun m m' θ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_ }, ?_, ?_, ?_⟩
  · obtain ⟨⟨x, w⟩, e⟩ := z
    show γ (((B ⊗ W) ⊗ Δ[1]).map θ ((x, w), e)) = X.map θ (γ ((x, w), e))
    by_cases hx : x ∈ A.obj m
    · have hx' : B.map θ x ∈ A.obj m' := A.map θ hx
      exact (dif_pos hx').trans ((NatTrans.naturality_apply k θ
        ((⟨(x, w), Or.inr ⟨hx, trivial⟩⟩, e) : ((A.unionProd W' : SSet.{u}) ⊗ Δ[1]).obj m)).trans
          (congrArg (X.map θ) (show γ ((x, w), e) = _ from dif_pos hx).symm))
    · obtain ⟨y, rfl⟩ := (hcov x).resolve_left hx
      rw [hγ]
      refine Eq.trans ?_ ((hγ (B'.map θ y) (W.map θ w) ((Δ[1] : SSet.{u}).map θ e)).trans
        (NatTrans.naturality_apply H θ (((y, w), e) : ((B' ⊗ W) ⊗ Δ[1]).obj m)))
      exact congrArg (fun x ↦ γ ((x, W.map θ w), (Δ[1] : SSet.{u}).map θ e))
        (NatTrans.naturality_apply i θ y).symm
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, w⟩ ↦ ?_
    by_cases hx : x ∈ A.obj m
    · exact (dif_pos hx).trans (ConcreteCategory.congr_hom (NatTrans.congr_app k₀ m)
        (⟨(x, w), Or.inr ⟨hx, trivial⟩⟩ : (A.unionProd W' : SSet.{u}).obj m))
    · obtain ⟨y, rfl⟩ := (hcov x).resolve_left hx
      exact (hγ y w _).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app H₀ m) ((y, w) : (B' ⊗ W).obj m))
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, w⟩ ↦ ?_
    by_cases hx : x ∈ A.obj m
    · exact (dif_pos hx).trans (ConcreteCategory.congr_hom (NatTrans.congr_app k₁ m)
        (⟨(x, w), Or.inr ⟨hx, trivial⟩⟩ : (A.unionProd W' : SSet.{u}).obj m))
    · obtain ⟨y, rfl⟩ := (hcov x).resolve_left hx
      exact (hγ y w _).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app H₁ m) ((y, w) : (B' ⊗ W).obj m))
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨x, w⟩, hz⟩, e⟩ ↦ ?_
    by_cases hx : x ∈ A.obj m
    · exact dif_pos hx
    · obtain ⟨y, rfl⟩ := (hcov x).resolve_left hx
      refine (hγ y w e).trans (hHk (y, w) ?_ e)
      rcases hz with ⟨-, hw⟩ | ⟨hy, -⟩
      exacts [Or.inl ⟨trivial, hw⟩, absurd hy hx]

/-- Cocones extend along a deformation of the whole into a part which it keeps. -/
theorem ExtendsCocones.of_deformation [Quasicategory X] {A : B.Subcomplex} (h : B ⊗ Δ[1] ⟶ B)
    (h₀ : ι₀ ≫ h = 𝟙 B) (hA : A.unionProd Λ[1, Fin.last 1] ≤ A.preimage h) (G : B ⟶ X) :
    ExtendsCocones A G := fun W' a k k₀ k₁ ↦
  exists_coconeExtension_of_deformation h A W' h₀ hA G a k k₀ k₁

/-- If cocones extend from `A` to `U ⊇ A` and from `U` to the whole, they extend from `A`. -/
theorem ExtendsCocones.trans {A U : B.Subcomplex} {G : B ⟶ X} (hAU : A ≤ U)
    (hU : ExtendsCocones (A.preimage U.ι) (U.ι ≫ G)) (hB : ExtendsCocones U G) :
    ExtendsCocones A G := by
  classical
  intro W W' a k k₀ k₁
  let A' : (U : SSet.{u}).Subcomplex := A.preimage U.ι
  let j : (A'.unionProd W' : SSet.{u}) ⟶ (A.unionProd W' : SSet.{u}) :=
    Subcomplex.lift ((A'.unionProd W').ι ≫ U.ι ▷ W) (by
      rintro m - ⟨⟨⟨x, w⟩, hz⟩, rfl⟩
      exact hz)
  obtain ⟨H, H₀, H₁, hH⟩ := hU W' a (j ▷ Δ[1] ≫ k) (by rw [ι₀_comp_assoc, k₀]; rfl)
    (by rw [ι₁_comp_assoc, k₁]; rfl)
  have hHk : ∀ {m} (x : (U : SSet.{u}).obj m) (w : W.obj m)
      (hz : (x, w) ∈ (A'.unionProd W').obj m) (e : (Δ[1] : SSet.{u}).obj m),
      H.app m ((x, w), e) = k.app m (⟨(x.1, w), hz⟩, e) :=
    fun {m} x w hz e ↦ ConcreteCategory.congr_hom (NatTrans.congr_app hH m)
      ((⟨(x, w), hz⟩, e) : ((A'.unionProd W' : SSet.{u}) ⊗ Δ[1]).obj m)
  let v : ∀ {m}, ((U.unionProd W' : SSet.{u}) ⊗ Δ[1]).obj m → X.obj m := fun {m} z ↦
    if hx : z.1.1.1 ∈ U.obj m then H.app m ((⟨z.1.1.1, hx⟩, z.1.1.2), z.2)
    else k.app m (⟨z.1.1, by
      rcases z.1.2 with ⟨-, hw⟩ | ⟨hU', -⟩
      exacts [Or.inl ⟨trivial, hw⟩, absurd hU' hx]⟩, z.2)
  have hv : ∀ {m} (z : ((U.unionProd W' : SSet.{u}) ⊗ Δ[1]).obj m)
      (hz : z.1.1 ∈ (A.unionProd W').obj m), v z = k.app m (⟨z.1.1, hz⟩, z.2) :=
    fun {m} z hz ↦ by
      by_cases hx : z.1.1.1 ∈ U.obj m
      · exact (dif_pos hx).trans (hHk ⟨_, hx⟩ _ hz _)
      · exact dif_neg hx
  let k' : (U.unionProd W' : SSet.{u}) ⊗ Δ[1] ⟶ X :=
    { app := fun m ↦ ↾v
      naturality := fun m m' θ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
        obtain ⟨⟨⟨x, w⟩, hz⟩, e⟩ := z
        show v (((U.unionProd W' : SSet.{u}) ⊗ Δ[1]).map θ (⟨(x, w), hz⟩, e)) =
          X.map θ (v (⟨(x, w), hz⟩, e))
        by_cases hx : x ∈ U.obj m
        · have hx' : B.map θ x ∈ U.obj m' := U.map θ hx
          exact (dif_pos hx').trans ((NatTrans.naturality_apply H θ
            (((⟨x, hx⟩, w), e) : (((U : SSet.{u}) ⊗ W) ⊗ Δ[1]).obj m)).trans
              (congrArg (X.map θ) (show v (⟨(x, w), hz⟩, e) = _ from dif_pos hx).symm))
        · have hz' : (x, w) ∈ (A.unionProd W').obj m := by
            rcases hz with ⟨-, hw⟩ | ⟨hU', -⟩
            exacts [Or.inl ⟨trivial, hw⟩, absurd hU' hx]
          exact (hv (((U.unionProd W' : SSet.{u}) ⊗ Δ[1]).map θ (⟨(x, w), hz⟩, e))
            ((A.unionProd W').map θ hz')).trans ((NatTrans.naturality_apply k θ
            ((⟨(x, w), hz'⟩, e) : ((A.unionProd W' : SSet.{u}) ⊗ Δ[1]).obj m)).trans
              (congrArg (X.map θ) (hv (⟨(x, w), hz⟩, e) hz').symm)) }
  have end₀ : ι₀ ≫ k' = (U.unionProd W').ι ≫ fst _ _ ≫ G :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x, w⟩, hz⟩ ↦ by
      show v (ι₀.app m ⟨(x, w), hz⟩) = G.app m x
      by_cases hx : x ∈ U.obj m
      · exact (dif_pos hx).trans (ConcreteCategory.congr_hom (NatTrans.congr_app H₀ m)
          ((⟨x, hx⟩, w) : ((U : SSet.{u}) ⊗ W).obj m))
      · exact (dif_neg hx).trans (ConcreteCategory.congr_hom (NatTrans.congr_app k₀ m) _)
  have end₁ : ι₁ ≫ k' = (U.unionProd W').ι ≫ snd _ _ ≫ a :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x, w⟩, hz⟩ ↦ by
      show v (ι₁.app m ⟨(x, w), hz⟩) = a.app m w
      by_cases hx : x ∈ U.obj m
      · exact (dif_pos hx).trans (ConcreteCategory.congr_hom (NatTrans.congr_app H₁ m)
          ((⟨x, hx⟩, w) : ((U : SSet.{u}) ⊗ W).obj m))
      · exact (dif_neg hx).trans (ConcreteCategory.congr_hom (NatTrans.congr_app k₁ m) _)
  obtain ⟨L, L₀, L₁, hL⟩ := hB W' a k' end₀ end₁
  refine ⟨L, L₀, L₁, SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨z, hz⟩, e⟩ ↦ ?_⟩
  have hz' : z ∈ (U.unionProd W').obj m := by
    rcases hz with ⟨-, hw⟩ | ⟨hA', -⟩
    exacts [Or.inl ⟨trivial, hw⟩, Or.inr ⟨hAU m hA', trivial⟩]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hL m)
    ((⟨z, hz'⟩, e) : ((U.unionProd W' : SSet.{u}) ⊗ Δ[1]).obj m)).trans (hv (⟨z, hz'⟩, e) hz)

end SSet
