import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Slices
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.VertexSlices
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalOverBase
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The cylinder of an injective map

For an injective map `f : L ⟶ B` the simplices of `B ⊗ Δ[1]` whose part at time `0` is in the
image form a simplicial set, with `L` as the full part at time `0` and `B` as that at time `1`.
It is a quasicategory if `L` and `B` are, and its slice over a vertex at time `1` on the vertices
at time `0` is the slice of `B` pulled back along `f`.

## Main definitions and results

* `SSet.imageCylinder`, with `imageCylinder.inclSource`, `inclBase`, `proj`
* `SSet.imageCylinder.quasicategory`
* `SSet.imageCylinder.toSlice`, an isomorphism
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

noncomputable section

namespace SSet

variable {L B : SSet.{u}} (f : L ⟶ B)

/-- The simplices of `B ⊗ Δ[1]` whose part at time `0` is in the image. -/
def imageCylinder : (B ⊗ Δ[1]).Subcomplex where
  obj m := {z | ∀ ⦃k : SimplexCategoryᵒᵖ⦄ (g : m ⟶ k),
    (∀ i, stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map g z.2) i = 0) →
      B.map g z.1 ∈ Set.range (f.app k)}
  map φ z hz k g hg := by
    show B.map g (B.map φ z.1) ∈ _
    rw [← B.map_comp_apply]
    exact hz (φ ≫ g) fun i ↦ hg i

namespace imageCylinder

/-- The time `c` in all degrees. -/
def timeConst (c : Fin 2) (m : SimplexCategoryᵒᵖ) : (Δ[1] : SSet.{u}).obj m :=
  stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋1⦌ c)

/-- The source at time `0`. -/
def inclSource : L ⟶ (imageCylinder f : SSet.{u}) :=
  Subcomplex.lift
    (lift f (toPt_o L ≫ yonedaEquiv.symm (timeConst 0 (op ⦋0⦌)))) (by
    rintro m - ⟨l, rfl⟩ k g -
    exact ⟨L.map g l, NatTrans.naturality_apply f g l⟩)

/-- The base at time `1`. -/
def inclBase : B ⟶ (imageCylinder f : SSet.{u}) :=
  Subcomplex.lift
    (lift (𝟙 B) (toPt_o B ≫ yonedaEquiv.symm (timeConst 1 (op ⦋0⦌)))) (by
    rintro m - ⟨b, rfl⟩ k g hg
    exact absurd (hg 0) (show (1 : Fin 2) ≠ 0 by decide))

/-- The projection to the base. -/
def proj : (imageCylinder f : SSet.{u}) ⟶ B :=
  (imageCylinder f).ι ≫ fst _ _

/-- The cylinder on the source. -/
def ofSource : L ⊗ Δ[1] ⟶ (imageCylinder f : SSet.{u}) :=
  Subcomplex.lift (f ▷ Δ[1]) (by
    rintro m - ⟨⟨l, t⟩, rfl⟩ k g -
    exact ⟨L.map g l, NatTrans.naturality_apply f g l⟩)

/-- The vertices at time `0`. -/
def IsSource (v : (imageCylinder f : SSet.{u}) _⦋0⦌) : Prop :=
  stdSimplex.asOrderHom v.1.2 0 = 0

/-- All vertices of a simplex in the part at time `0` are at time `0`. -/
theorem time_eq_zero {m : SimplexCategoryᵒᵖ} {z : (imageCylinder f : SSet.{u}).obj m}
    (h : z ∈ ((imageCylinder f : SSet.{u}).fullSubcomplex_o (IsSource f)).obj m)
    (i : Fin (m.unop.len + 1)) : stdSimplex.asOrderHom z.1.2 i = 0 :=
  h i

theorem inclSource_mem {m : SimplexCategoryᵒᵖ} (l : L.obj m) :
    (inclSource f).app m l ∈ ((imageCylinder f : SSet.{u}).fullSubcomplex_o (IsSource f)).obj m :=
  fun _ ↦ rfl

/-- The simplices at time `0` come from the source. -/
theorem exists_eq_inclSource {m : SimplexCategoryᵒᵖ} (z : (imageCylinder f : SSet.{u}).obj m)
    (h : z ∈ ((imageCylinder f : SSet.{u}).fullSubcomplex_o (IsSource f)).obj m) :
    ∃ l, (inclSource f).app m l = z := by
  obtain ⟨⟨σ, t⟩, hz⟩ := z
  obtain ⟨l, hl⟩ := hz (𝟙 m) fun i ↦ by
    rw [Functor.map_id_apply]
    exact time_eq_zero f h i
  rw [Functor.map_id_apply] at hl
  exact ⟨l, Subtype.ext (Prod.ext hl (stdSimplex.ext _ _ fun i ↦ (time_eq_zero f h i).symm))⟩

theorem inclSource_injective [Mono f] (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((inclSource f).app m) := fun _ _ h ↦
  (mono_iff_injective (f.app m)).1 inferInstance (congrArg (fun z ↦ z.1.1) h)

instance mono_inclSource [Mono f] : Mono (inclSource f) := by
  have : ∀ m, Mono ((inclSource f).app m) := fun m ↦
    (mono_iff_injective _).2 (inclSource_injective f m)
  exact NatTrans.mono_of_mono_app _

/-- The cylinder of quasicategories is one. -/
theorem quasicategory [Quasicategory L] [Quasicategory B] [Mono f] :
    Quasicategory (imageCylinder f : SSet.{u}) where
  hornFilling' n i σ₀ h₀ hn := by
    have : Quasicategory (Δ[1] : SSet.{u}) :=
      InfinityCat.quasicategory_of_iso (stdSimplex.isoNerve 1).symm
    obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling h₀ hn (σ₀ ≫ (imageCylinder f).ι ≫ fst _ _)
    obtain ⟨t, ht⟩ := Quasicategory.hornFilling h₀ hn (σ₀ ≫ (imageCylinder f).ι ≫ snd _ _)
    have hlast : Fin.last (n + 2) ∉ ({i} : Set (Fin (n + 3))) := fun h ↦
      hn.ne (Set.mem_singleton_iff.1 h).symm
    by_cases hz : ∀ j, stdSimplex.asOrderHom (yonedaEquiv t) j = 0
    · -- the horn lies at time zero
      have hfac : Subcomplex.range σ₀ ≤ Subcomplex.range (inclSource f) := by
        rintro m - ⟨x, rfl⟩
        refine exists_eq_inclSource f _ fun j ↦ ?_
        show stdSimplex.asOrderHom (σ₀.app m x).1.2 j = 0
        have hx : (σ₀.app m x).1.2 = t.app m x.1 :=
          (ConcreteCategory.congr_hom (NatTrans.congr_app ht m) x :)
        rw [hx]
        obtain ⟨e, rfl⟩ : ∃ e, t = yonedaEquiv.symm e := ⟨_, (yonedaEquiv.symm_apply_apply t).symm⟩
        rw [Equiv.apply_symm_apply] at hz
        exact hz ((stdSimplex.objEquiv x.1).toOrderHom j)
      let l₀ := Subcomplex.lift σ₀ hfac ≫ inv (Subcomplex.toRange (inclSource f))
      obtain ⟨l, hl⟩ := Quasicategory.hornFilling h₀ hn l₀
      refine ⟨l ≫ inclSource f, ?_⟩
      have h : l₀ ≫ inclSource f = σ₀ := by
        conv_lhs => rw [← Subcomplex.toRange_ι (inclSource f)]
        rw [Category.assoc, IsIso.inv_hom_id_assoc, Subcomplex.lift_ι]
      rw [← Category.assoc, ← hl, h]
    · -- the last vertex is at time one
      refine ⟨Subcomplex.lift (lift τ t) ?_, (cancel_mono (imageCylinder f).ι).1 ?_⟩
      · rintro m - ⟨x, rfl⟩ k g hg
        show B.map g (τ.app m x) ∈ _
        let y := (Δ[n + 2] : SSet.{u}).map g x
        have hy : y ∈ (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj k := by
          refine (mem_horn_iff i _).2 fun h ↦ ?_
          rcases h.symm ▸ Set.mem_univ (Fin.last (n + 2)) with ⟨j, hj⟩ | h'
          · refine hz fun a ↦ le_antisymm ?_ (Fin.zero_le _)
            refine ((stdSimplex.asOrderHom (yonedaEquiv t)).monotone (Fin.le_last a)).trans_eq ?_
            refine Eq.trans ?_ (hg j)
            show _ = stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map g (t.app m x)) j
            rw [← NatTrans.naturality_apply t g x]
            obtain ⟨e, rfl⟩ : ∃ e, t = yonedaEquiv.symm e :=
              ⟨_, (yonedaEquiv.symm_apply_apply t).symm⟩
            rw [Equiv.apply_symm_apply, ← hj]
            rfl
          · exact hlast h'
        have e₁ : (σ₀.app k ⟨y, hy⟩).1.1 = B.map g (τ.app m x) :=
          (ConcreteCategory.congr_hom (NatTrans.congr_app hτ k) ⟨y, hy⟩ :).trans
            (NatTrans.naturality_apply τ g x)
        have e₂ : (σ₀.app k ⟨y, hy⟩).1.2 = (Δ[1] : SSet.{u}).map g (t.app m x) :=
          (ConcreteCategory.congr_hom (NatTrans.congr_app ht k) ⟨y, hy⟩ :).trans
            (NatTrans.naturality_apply t g x)
        have hmem := (σ₀.app k ⟨y, hy⟩).2 (𝟙 k) fun j ↦ by
          rw [Functor.map_id_apply, e₂]
          exact hg j
        rwa [Functor.map_id_apply, e₁] at hmem
      · exact CartesianMonoidalCategory.hom_ext _ _ (hτ :) (ht :)

section Slice

variable (b : B _⦋0⦌)

/-- Time `0` except at the last vertex. -/
def lastTime (m : SimplexCategory) : ⦋m.len + 1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := Fin.lastCases (1 : Fin 2) fun _ ↦ 0
      monotone' := fun i j h ↦ by
        induction j using Fin.lastCases with
        | last => simp only [Fin.lastCases_last]; exact Fin.le_last _
        | cast j =>
          induction i using Fin.lastCases with
          | last => exact absurd h (not_le.2 (Fin.castSucc_lt_last j))
          | cast i => simp }

theorem lastTime_last (m : SimplexCategory) :
    (lastTime m).toOrderHom (Fin.last (m.len + 1)) = (1 : Fin 2) :=
  Fin.lastCases_last (motive := fun _ ↦ Fin 2)

theorem lastTime_castSucc (m : SimplexCategory) (i : Fin (m.len + 1)) :
    (lastTime m).toOrderHom i.castSucc = (0 : Fin 2) :=
  Fin.lastCases_castSucc (motive := fun _ ↦ Fin 2) i

theorem extendLast_lastTime {a c : SimplexCategory} (g : a ⟶ c) :
    overVertex.extendLast g ≫ lastTime c = lastTime a := by
  ext i : 3
  induction i using Fin.lastCases with
  | last =>
    exact ((congrArg (lastTime c).toOrderHom (overVertex.extendLast_last g)).trans
      (lastTime_last c)).trans (lastTime_last a).symm
  | cast i =>
    exact ((congrArg (lastTime c).toOrderHom (overVertex.extendLast_castSucc g i)).trans
      (lastTime_castSucc c _)).trans (lastTime_castSucc a i).symm

/-- A simplex over the vertex with initial face from the source, in the slice of the cylinder. -/
theorem mem_of_initialFace {m : SimplexCategoryᵒᵖ} (σ : (overVertex b).obj m) (l : L.obj m)
    (h : (overVertex.forget b).app m σ = f.app m l) :
    ((σ.1, stdSimplex.objEquiv.symm (lastTime m.unop)) : (B ⊗ Δ[1]).obj (op ⦋m.unop.len + 1⦌)) ∈
      (imageCylinder f).obj (op ⦋m.unop.len + 1⦌) := by
  intro k g hg
  have hlt : ∀ i, g.unop.toOrderHom i ≠ Fin.last (m.unop.len + 1) := fun i hi ↦
    absurd (((congrArg (lastTime m.unop).toOrderHom hi).trans (lastTime_last _)).symm.trans
      (show (lastTime m.unop).toOrderHom (g.unop.toOrderHom i) = (0 : Fin 2) from hg i))
      (by decide)
  let g₀ : k.unop ⟶ m.unop := SimplexCategory.Hom.mk
    { toFun := fun i ↦ (g.unop.toOrderHom i).castPred (hlt i)
      monotone' := fun i j hij ↦ g.unop.toOrderHom.monotone hij }
  let g' : m ⟶ k := g₀.op
  have e : g = (overVertex.initialFace m.unop).op ≫ g' := Quiver.Hom.unop_inj (by
    ext i : 3
    show _ = ((g.unop.toOrderHom i).castPred (hlt i)).castSucc
    exact (Fin.castSucc_castPred _ _).symm)
  refine ⟨L.map g' l, ?_⟩
  rw [NatTrans.naturality_apply, ← h, e, B.map_comp_apply]
  rfl

/-- The simplices of the slice of `B` with initial face from the source, as the slice of the
cylinder on the vertices at time `0`. -/
def toSlice : (baseChange.complex f (overVertex.forget b) : SSet.{u}) ⟶
    (Canon.RelativeExtension.slice (IsSource f) ((inclBase f).app _ b) : SSet.{u}) where
  app m := ↾fun z ↦ ⟨⟨⟨(z.1.1.1, stdSimplex.objEquiv.symm (lastTime m.unop)),
      mem_of_initialFace f b z.1.1 z.1.2 z.2⟩,
    Subtype.ext (Prod.ext z.1.1.2 (stdSimplex.ext _ _ fun i ↦ lastTime_last m.unop))⟩,
    fun i ↦ lastTime_castSucc m.unop i⟩
  naturality a c g := ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext ?_ ?_)))
    · change B.map (overVertex.extendLast g.unop).op z.1.1.1 = _
      rfl
    · exact congrArg stdSimplex.objEquiv.symm (extendLast_lastTime g.unop).symm

instance isIso_toSlice [Mono f] : IsIso (toSlice f b) := by
  have : ∀ m, IsIso ((toSlice f b).app m) := fun m ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · exact NatIso.isIso_of_isIso_app _
  · rintro ⟨⟨σ, l⟩, h⟩ ⟨⟨σ', l'⟩, h'⟩ e
    obtain rfl : σ = σ' := Subtype.ext (congrArg (fun z ↦ z.1.1.1.1) e)
    obtain rfl : l = l' := (mono_iff_injective (f.app m)).1 inferInstance (h.symm.trans h')
    rfl
  · rintro ⟨⟨⟨⟨σ, t⟩, hz⟩, hlast⟩, hs⟩
    have ht : t = stdSimplex.objEquiv.symm (lastTime m.unop) := stdSimplex.ext _ _ fun i ↦ by
      induction i using Fin.lastCases with
      | last =>
        refine Eq.trans ?_ (lastTime_last m.unop).symm
        exact congrArg (fun z ↦ stdSimplex.asOrderHom z.1.2 0) hlast
      | cast i => exact (hs i).trans (lastTime_castSucc m.unop i).symm
    subst ht
    obtain ⟨l, hl⟩ := hz (overVertex.initialFace m.unop).op fun i ↦ lastTime_castSucc m.unop i
    exact ⟨⟨(⟨σ, congrArg (fun z ↦ z.1.1) hlast⟩, l), hl.symm⟩, rfl⟩

end Slice

end imageCylinder

end SSet
