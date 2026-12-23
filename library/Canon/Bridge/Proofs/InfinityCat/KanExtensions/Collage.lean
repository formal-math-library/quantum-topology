import Canon.Bridge.Proofs.InfinityCat.EquivalenceExtension.Cylinder

/-!
# The collage of a map of simplicial sets

The collage of `f : C ⟶ D` has as simplices the simplices of `D ⊗ Δ[1]` with a natural choice of
lifts to `C` of their faces at time `0`.  It contains `C` at time `0` and `D` at time `1`, projects
to `D`, and the projection is left adjoint to the inclusion of `D`.  It is a quasicategory if `C`
and `D` are, and its slice over a vertex `d` at time `1` on the vertices at time `0` is the pullback
along `f` of the slice of `D` over `d`.

## Main definitions

* `SSet.mapCollage`, with `mapCollage.inclSource`, `mapCollage.inclBase`, `mapCollage.proj`
* `SSet.mapCollage.toBase`, the unit of the adjunction between the projection and the inclusion
* `SSet.mapCollage.toSlice`

## Main results

* `SSet.mapCollage.quasicategory`
* `SSet.mapCollage.isIso_toSlice`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

noncomputable section

namespace SSet

namespace mapCollage

variable {C D : SSet.{u}} (f : C ⟶ D)

/-- The simplices of the collage: a simplex of `D`, its times and compatible lifts of its faces at
time `0`. -/
structure Simplex (m : SimplexCategoryᵒᵖ) : Type u where
  /-- The simplex of the base. -/
  base : D.obj m
  /-- The times of the vertices. -/
  time : (Δ[1] : SSet.{u}).obj m
  /-- The lifts of the faces at time `0`. -/
  source : ∀ ⦃k : SimplexCategoryᵒᵖ⦄ (g : m ⟶ k),
    (∀ i, stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map g time) i = 0) → C.obj k
  f_source : ∀ ⦃k : SimplexCategoryᵒᵖ⦄ (g : m ⟶ k) h, f.app k (source g h) = D.map g base
  map_source : ∀ ⦃k k' : SimplexCategoryᵒᵖ⦄ (g : m ⟶ k) (φ : k ⟶ k') h h',
    C.map φ (source g h) = source (g ≫ φ) h'

namespace Simplex

variable {f}

theorem eq_of {m : SimplexCategoryᵒᵖ} {z z' : Simplex f m} (h₀ : z.base = z'.base)
    (h₁ : z.time = z'.time)
    (h₂ : ∀ ⦃k : SimplexCategoryᵒᵖ⦄ (g : m ⟶ k) h h', z.source g h = z'.source g h') : z = z' := by
  obtain ⟨b, t, s, _, _⟩ := z
  obtain ⟨b', t', s', _, _⟩ := z'
  obtain rfl : b = b' := h₀
  obtain rfl : t = t' := h₁
  obtain rfl : s = s' := funext fun k ↦ funext fun g ↦ funext fun h ↦ h₂ g h h
  rfl

theorem source_congr {m k : SimplexCategoryᵒᵖ} (z : Simplex f m) {g g' : m ⟶ k} (e : g = g') (h)
    (h') : z.source g h = z.source g' h' := by
  subst e
  rfl

/-- A face of a simplex of the collage. -/
def map {m m' : SimplexCategoryᵒᵖ} (φ : m ⟶ m') (z : Simplex f m) : Simplex f m' where
  base := D.map φ z.base
  time := (Δ[1] : SSet.{u}).map φ z.time
  source _ g h := z.source (φ ≫ g) fun i ↦ (congrArg (stdSimplex.asOrderHom · i)
    ((Δ[1] : SSet.{u}).map_comp_apply φ g z.time)).trans (h i)
  f_source _ g h := (z.f_source _ _).trans (D.map_comp_apply φ g z.base)
  map_source _ _ g ψ _ h' := (z.map_source _ ψ _ (by
    rw [Category.assoc, Functor.map_comp_apply]
    exact h')).trans (z.source_congr (Category.assoc φ g ψ) _ _)

end Simplex

end mapCollage

variable {C D : SSet.{u}} (f : C ⟶ D)

/-- The collage of a map of simplicial sets. -/
def mapCollage : SSet.{u} where
  obj m := mapCollage.Simplex f m
  map φ := ↾mapCollage.Simplex.map φ
  map_id _ := ConcreteCategory.hom_ext _ _ fun z ↦ mapCollage.Simplex.eq_of
    (D.map_id_apply _ z.base) ((Δ[1] : SSet.{u}).map_id_apply _ z.time)
    fun _ g _ _ ↦ z.source_congr (Category.id_comp g) _ _
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun z ↦ mapCollage.Simplex.eq_of
    (D.map_comp_apply φ ψ z.base) ((Δ[1] : SSet.{u}).map_comp_apply φ ψ z.time)
    fun _ g _ _ ↦ z.source_congr (Category.assoc φ ψ g) _ _

namespace mapCollage

open imageCylinder (timeConst lastTime lastTime_last lastTime_castSucc extendLast_lastTime)

/-- No face of a simplex at time `1` is at time `0`. -/
theorem false_of_time_one {m k : SimplexCategoryᵒᵖ} {g : m ⟶ k}
    (h : ∀ i, stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map g (timeConst 1 m)) i = 0) : False :=
  (show (1 : Fin 2) ≠ 0 by decide) (h 0)

/-- The source at time `0`. -/
def inclSource : C ⟶ mapCollage f where
  app m := ↾fun l ↦
    { base := f.app m l
      time := timeConst 0 m
      source := fun _ g _ ↦ C.map g l
      f_source := fun _ g _ ↦ NatTrans.naturality_apply f g l
      map_source := fun _ _ g φ _ _ ↦ (C.map_comp_apply g φ l).symm }
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun l ↦ Simplex.eq_of
    (NatTrans.naturality_apply f φ l) rfl fun _ g _ _ ↦ (C.map_comp_apply φ g l).symm

/-- The base at time `1`. -/
def inclBase : D ⟶ mapCollage f where
  app m := ↾fun b ↦
    { base := b
      time := timeConst 1 m
      source := fun _ _ h ↦ (false_of_time_one h).elim
      f_source := fun _ _ h ↦ (false_of_time_one h).elim
      map_source := fun _ _ _ _ h ↦ (false_of_time_one h).elim }
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Simplex.eq_of rfl rfl
    fun _ _ h ↦ (false_of_time_one h).elim

/-- The projection to the base. -/
def proj : mapCollage f ⟶ D where
  app m := ↾fun z ↦ z.base

@[reassoc (attr := simp)]
theorem inclSource_proj : inclSource f ≫ proj f = f := rfl

@[reassoc (attr := simp)]
theorem inclBase_proj : inclBase f ≫ proj f = 𝟙 D := rfl

/-- The time of the simplices. -/
def timeMap : mapCollage f ⟶ Δ[1] where
  app m := ↾fun z ↦ z.time

/-- The vertices at time `0`. -/
def IsSource (v : (mapCollage f) _⦋0⦌) : Prop :=
  stdSimplex.asOrderHom v.time 0 = 0

theorem time_eq_zero {m : SimplexCategoryᵒᵖ} {z : (mapCollage f).obj m}
    (h : z ∈ ((mapCollage f).fullSubcomplex_o (IsSource f)).obj m) (i : Fin (m.unop.len + 1)) :
    stdSimplex.asOrderHom z.time i = 0 :=
  h i

theorem inclSource_mem {m : SimplexCategoryᵒᵖ} (l : C.obj m) :
    (inclSource f).app m l ∈ ((mapCollage f).fullSubcomplex_o (IsSource f)).obj m :=
  fun _ ↦ rfl

theorem time_id {m : SimplexCategoryᵒᵖ} {z : (mapCollage f).obj m}
    (h : ∀ i, stdSimplex.asOrderHom z.time i = 0) (i : Fin (m.unop.len + 1)) :
    stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map (𝟙 m) z.time) i = 0 := by
  rw [Functor.map_id_apply]
  exact h i

/-- A simplex at time `0` comes from the source. -/
theorem inclSource_source {m : SimplexCategoryᵒᵖ} (z : (mapCollage f).obj m)
    (h : ∀ i, stdSimplex.asOrderHom z.time i = 0) :
    (inclSource f).app m (z.source (𝟙 m) (time_id f h)) = z :=
  Simplex.eq_of ((z.f_source _ _).trans (D.map_id_apply _ z.base))
    (stdSimplex.ext _ _ fun i ↦ (h i).symm)
    fun _ g _ h' ↦ (z.map_source (𝟙 m) g _ (by rw [Category.id_comp]; exact h')).trans
      (z.source_congr (Category.id_comp g) _ _)

theorem inclSource_injective (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((inclSource f).app m) := fun l l' e ↦ by
  have key : ∀ {z z' : Simplex f m} (_ : z = z') h h',
      z.source (𝟙 m) h = z'.source (𝟙 m) h' := by
    rintro z _ rfl _ _
    rfl
  exact (C.map_id_apply _ l).symm.trans
    ((key e (fun _ ↦ rfl) fun _ ↦ rfl).trans (C.map_id_apply _ l'))

instance mono_inclSource : Mono (inclSource f) := by
  have : ∀ m, Mono ((inclSource f).app m) := fun m ↦
    (mono_iff_injective _).2 (inclSource_injective f m)
  exact NatTrans.mono_of_mono_app _

/-- The source as the full part on the vertices at time `0`. -/
def sourceIso : C ≅ ((mapCollage f).fullSubcomplex_o (IsSource f) : SSet.{u}) where
  hom := Subcomplex.lift (inclSource f) (by
    rintro m - ⟨l, rfl⟩
    exact inclSource_mem f l)
  inv :=
    { app := fun m ↦ ↾fun z ↦ z.1.source (𝟙 m) (time_id f (time_eq_zero f z.2))
      naturality := fun m m' φ ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        inclSource_injective f m' (((inclSource_source f ((mapCollage f).map φ z.1)
          (time_eq_zero f (((mapCollage f).fullSubcomplex_o (IsSource f)).map φ z.2))).trans
          (congrArg ((mapCollage f).map φ) (inclSource_source f z.1 (time_eq_zero f z.2)).symm)).trans
            (NatTrans.naturality_apply (inclSource f) φ _).symm) }
  hom_inv_id := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun l ↦ C.map_id_apply _ l
  inv_hom_id := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    Subtype.ext (inclSource_source f z.1 (time_eq_zero f z.2))

theorem sourceIso_hom_ι :
    (sourceIso f).hom ≫ ((mapCollage f).fullSubcomplex_o (IsSource f)).ι = inclSource f :=
  rfl

/-- The collage of quasicategories is one. -/
theorem quasicategory [Quasicategory C] [Quasicategory D] : Quasicategory (mapCollage f) where
  hornFilling' n i σ₀ h₀ hn := by
    have : Quasicategory (Δ[1] : SSet.{u}) :=
      InfinityCat.quasicategory_of_iso (stdSimplex.isoNerve 1).symm
    obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling h₀ hn (σ₀ ≫ proj f)
    obtain ⟨t, ht⟩ := Quasicategory.hornFilling h₀ hn (σ₀ ≫ timeMap f)
    have hlast : Fin.last (n + 2) ∉ ({i} : Set (Fin (n + 3))) := fun h ↦
      hn.ne (Set.mem_singleton_iff.1 h).symm
    obtain ⟨e, rfl⟩ : ∃ e, t = yonedaEquiv.symm e := ⟨_, (yonedaEquiv.symm_apply_apply t).symm⟩
    obtain ⟨b, rfl⟩ : ∃ b, τ = yonedaEquiv.symm b := ⟨_, (yonedaEquiv.symm_apply_apply τ).symm⟩
    by_cases hz : ∀ j, stdSimplex.asOrderHom e j = 0
    · -- the horn lies at time zero
      have hfac : ∀ m x j, stdSimplex.asOrderHom (σ₀.app m x).time j = 0 := fun m x j ↦ by
        rw [show (σ₀.app m x).time = (yonedaEquiv.symm e).app m x.1 from
          (ConcreteCategory.congr_hom (NatTrans.congr_app ht m) x :)]
        exact hz ((stdSimplex.objEquiv x.1).toOrderHom j)
      let σ₁ : (Λ[n + 2, i] : SSet.{u}) ⟶
          ((mapCollage f).fullSubcomplex_o (IsSource f) : SSet.{u}) :=
        Subcomplex.lift σ₀ (by rintro m - ⟨x, rfl⟩; exact hfac m x)
      obtain ⟨l, hl⟩ := Quasicategory.hornFilling h₀ hn (σ₁ ≫ (sourceIso f).inv)
      refine ⟨l ≫ inclSource f, ?_⟩
      have h : σ₁ ≫ (sourceIso f).inv ≫ inclSource f = σ₀ := by
        rw [← sourceIso_hom_ι, Iso.inv_hom_id_assoc]
        rfl
      rw [← Category.assoc, ← hl, Category.assoc, h]
    · -- the part at time zero is in the horn
      have hmem : ∀ ⦃k : SimplexCategoryᵒᵖ⦄ (g : op ⦋n + 2⦌ ⟶ k),
          (∀ a, stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map g e) a = 0) →
          stdSimplex.objEquiv.symm g.unop ∈
            (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj k := fun k g hg ↦ by
        refine (mem_horn_iff i _).2 fun h ↦ ?_
        rcases h.symm ▸ Set.mem_univ (Fin.last (n + 2)) with ⟨j, hj⟩ | h'
        · refine hz fun a ↦ le_antisymm ?_ (Fin.zero_le _)
          refine ((stdSimplex.asOrderHom e).monotone (Fin.le_last a)).trans_eq ?_
          refine Eq.trans ?_ (hg j)
          rw [← hj]
          rfl
        · exact hlast h'
      have htime : ∀ ⦃k : SimplexCategoryᵒᵖ⦄ (g : op ⦋n + 2⦌ ⟶ k) (h) (a),
          stdSimplex.asOrderHom (σ₀.app k ⟨stdSimplex.objEquiv.symm g.unop, hmem g h⟩).time a
            = 0 := fun k g h a ↦ by
        rw [show (σ₀.app k ⟨_, hmem g h⟩).time = (Δ[1] : SSet.{u}).map g e from
          (ConcreteCategory.congr_hom (NatTrans.congr_app ht k) ⟨_, hmem g h⟩ :)]
        exact h a
      let z : Simplex f (op ⦋n + 2⦌) :=
        { base := b
          time := e
          source := fun k g h ↦ (σ₀.app k ⟨stdSimplex.objEquiv.symm g.unop, hmem g h⟩).source (𝟙 k)
            (time_id f (htime g h))
          f_source := fun k g h ↦ by
            refine (Simplex.f_source _ _ _).trans ((D.map_id_apply _ _).trans ?_)
            exact (ConcreteCategory.congr_hom (NatTrans.congr_app hτ k) ⟨_, hmem g h⟩ :)
          map_source := fun k k' g φ h h' ↦ by
            refine inclSource_injective f k' ((NatTrans.naturality_apply (inclSource f) φ _).trans ?_)
            rw [inclSource_source f _ (htime g h), inclSource_source f _ (htime (g ≫ φ) h')]
            exact (NatTrans.naturality_apply σ₀ φ ⟨_, hmem g h⟩).symm }
      refine ⟨yonedaEquiv.symm z, SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_⟩
      refine Simplex.eq_of ?_ ?_ fun k' g h h' ↦ ?_
      · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hτ k) x :)
      · exact (ConcreteCategory.congr_hom (NatTrans.congr_app ht k) x :)
      · refine inclSource_injective f k' ?_
        refine Eq.trans ?_ (inclSource_source f _ (htime ((stdSimplex.objEquiv x.1).op ≫ g) h')).symm
        refine Eq.trans ?_ (NatTrans.naturality_apply σ₀ g x).symm
        have hg : ∀ a, stdSimplex.asOrderHom ((mapCollage f).map g (σ₀.app k x)).time a = 0 := h
        refine Eq.trans ?_ (inclSource_source f _ hg)
        exact congrArg ((inclSource f).app k') ((σ₀.app k x).source_congr
          (Category.comp_id g).symm _ _)

/-- The unit of the adjunction between the projection and the inclusion of the base: it moves a
simplex forward in time. -/
def toBase : mapCollage f ⊗ Δ[1] ⟶ mapCollage f where
  app _ := ↾fun z ↦
    { base := z.1.base
      time := stdSimplex.objMk
        { toFun := fun i ↦ max (stdSimplex.asOrderHom z.1.time i) (stdSimplex.asOrderHom z.2 i)
          monotone' := fun _ _ hij ↦ max_le_max ((stdSimplex.asOrderHom z.1.time).monotone hij)
            ((stdSimplex.asOrderHom z.2).monotone hij) }
      source := fun _ g h ↦ z.1.source g fun i ↦
        le_antisymm ((le_max_left _ _).trans_eq (h i)) (Fin.zero_le _)
      f_source := fun _ g _ ↦ z.1.f_source g _
      map_source := fun _ _ g φ _ _ ↦ z.1.map_source g φ _ _ }
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦
    Simplex.eq_of rfl (stdSimplex.ext _ _ fun _ ↦ rfl) fun _ _ _ _ ↦ rfl

/-- The unit starts at the identity. -/
theorem ι₀_toBase : SSet.ι₀ ≫ toBase f = 𝟙 _ :=
  SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    Simplex.eq_of (z := (SSet.ι₀ ≫ toBase f).app m z) (z' := z) rfl
      (stdSimplex.ext _ _ fun _ ↦ max_eq_left (Fin.zero_le _)) fun _ _ _ _ ↦ rfl

/-- The unit ends at the projection followed by the inclusion of the base. -/
theorem ι₁_toBase : SSet.ι₁ ≫ toBase f = proj f ≫ inclBase f :=
  SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    Simplex.eq_of (z := (SSet.ι₁ ≫ toBase f).app m z) (z' := (proj f ≫ inclBase f).app m z) rfl
      (stdSimplex.ext _ _ fun _ ↦ max_eq_right (Fin.le_last _))
      fun _ _ _ h ↦ (false_of_time_one h).elim

/-- The unit is constant after projection. -/
theorem toBase_proj : toBase f ≫ proj f = fst _ _ ≫ proj f := rfl

theorem toBase_app_inclBase {m : SimplexCategoryᵒᵖ} (b : D.obj m)
    (t : (Δ[1] : SSet.{u}).obj m) :
    (toBase f).app m ((inclBase f).app m b, t) = (inclBase f).app m b :=
  Simplex.eq_of (z := (toBase f).app m ((inclBase f).app m b, t))
    (z' := (inclBase f).app m b) rfl (stdSimplex.ext _ _ fun _ ↦ max_eq_left (Fin.le_last _))
    fun _ _ _ h ↦ (false_of_time_one h).elim

/-- The unit is constant on the base. -/
theorem inclBase_toBase : inclBase f ▷ Δ[1] ≫ toBase f = fst _ _ ≫ inclBase f :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ toBase_app_inclBase f z.1 z.2

section Slice

variable (b : D _⦋0⦌)

theorem ne_last {m : SimplexCategory} {k : SimplexCategoryᵒᵖ} (g : op ⦋m.len + 1⦌ ⟶ k)
    (h : ∀ i, stdSimplex.asOrderHom
      ((Δ[1] : SSet.{u}).map g (stdSimplex.objEquiv.symm (lastTime m))) i = 0)
    (i : Fin (k.unop.len + 1)) : g.unop.toOrderHom i ≠ Fin.last (m.len + 1) := fun hi ↦
  absurd (((congrArg (lastTime m).toOrderHom hi).trans (lastTime_last m)).symm.trans
    (show (lastTime m).toOrderHom (g.unop.toOrderHom i) = (0 : Fin 2) from h i)) (by decide)

/-- The factorisation through the initial face of a face avoiding the last vertex. -/
def avoidLast {m : SimplexCategoryᵒᵖ} {k : SimplexCategoryᵒᵖ} (g : op ⦋m.unop.len + 1⦌ ⟶ k)
    (h : ∀ i : Fin (k.unop.len + 1), g.unop.toOrderHom i ≠ Fin.last (m.unop.len + 1)) : m ⟶ k :=
  Quiver.Hom.op (show k.unop ⟶ m.unop from SimplexCategory.Hom.mk
    { toFun := fun i ↦ (g.unop.toOrderHom i).castPred (h i)
      monotone' := fun _ _ hij ↦ g.unop.toOrderHom.monotone hij })

theorem initialFace_avoidLast {m : SimplexCategoryᵒᵖ} {k : SimplexCategoryᵒᵖ}
    (g : op ⦋m.unop.len + 1⦌ ⟶ k) (h) :
    (overVertex.initialFace m.unop).op ≫ avoidLast g h = g :=
  Quiver.Hom.unop_inj (by
    ext i : 3
    exact Fin.castSucc_castPred (g.unop.toOrderHom i) (h i))

/-- A simplex of the slice of the base with initial face from the source, as a simplex of the
collage. -/
def sliceSimplex {m : SimplexCategoryᵒᵖ}
    (z : (baseChange.complex f (overVertex.forget b) : SSet.{u}).obj m) :
    Simplex f (op ⦋m.unop.len + 1⦌) where
  base := z.1.1.1
  time := stdSimplex.objEquiv.symm (lastTime m.unop)
  source _ g h := C.map (avoidLast g (ne_last.{u} g h)) z.1.2
  f_source k g h := by
    rw [NatTrans.naturality_apply, ← z.2]
    exact (D.map_comp_apply _ _ z.1.1.1).symm.trans
      (congrArg (D.map · z.1.1.1) (initialFace_avoidLast g _))
  map_source k k' g φ h h' := (C.map_comp_apply _ φ z.1.2).symm.trans
    (congrArg (C.map · z.1.2) (Quiver.Hom.unop_inj (by ext i : 3; rfl)))

/-- The slice of the base pulled back along `f`, as the slice of the collage on the vertices at
time `0`. -/
def toSlice : (baseChange.complex f (overVertex.forget b) : SSet.{u}) ⟶
    (Canon.RelativeExtension.slice (IsSource f) ((inclBase f).app _ b) : SSet.{u}) where
  app m := ↾fun z ↦ ⟨⟨sliceSimplex f b z,
    Simplex.eq_of z.1.1.2 (stdSimplex.ext _ _ fun i ↦ lastTime_last m.unop)
      fun _ _ _ h ↦ (false_of_time_one h).elim⟩,
    fun i ↦ lastTime_castSucc m.unop i⟩
  naturality m m' φ := ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine Subtype.ext (Subtype.ext (Simplex.eq_of rfl ?_ fun k g h h' ↦ ?_))
    · exact congrArg stdSimplex.objEquiv.symm (extendLast_lastTime φ.unop).symm
    · refine ((C.map_comp_apply φ _ z.1.2).symm.trans ?_)
      refine congrArg (C.map · z.1.2) (Quiver.Hom.unop_inj ?_)
      ext i : 3
      refine Fin.castSucc_injective _ ?_
      exact ((overVertex.extendLast_castSucc φ.unop _).symm.trans
        (congrArg (overVertex.extendLast φ.unop).toOrderHom
          (Fin.castSucc_castPred (g.unop.toOrderHom i) (ne_last.{u} g h i)))).trans
        (Fin.castSucc_castPred ((overVertex.extendLast φ.unop).toOrderHom (g.unop.toOrderHom i))
          (ne_last.{u} ((overVertex.extendLast φ.unop).op ≫ g) h' i)).symm

theorem toSlice_forget : toSlice f b ≫
    (Canon.RelativeExtension.slice (IsSource f) ((inclBase f).app _ b)).ι ≫
      overVertex.forget ((inclBase f).app _ b) =
    (baseChange.complex f (overVertex.forget b)).ι ≫ snd _ _ ≫ inclSource f := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    Simplex.eq_of (z := (mapCollage f).map (overVertex.initialFace m.unop).op (sliceSimplex f b z))
      (z' := (inclSource f).app m z.1.2) z.2
      (stdSimplex.ext _ _ fun i ↦ lastTime_castSucc m.unop i) fun k g h h' ↦ ?_
  refine congrArg (C.map · z.1.2) (Quiver.Hom.unop_inj ?_)
  ext i : 3
  rfl

instance isIso_toSlice : IsIso (toSlice f b) := by
  have : ∀ m, IsIso ((toSlice f b).app m) := fun m ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · exact NatIso.isIso_of_isIso_app _
  · intro z z' e
    refine Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun y ↦ y.1.1.base) e)) ?_)
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (toSlice_forget f b) m)
    exact inclSource_injective f m ((h z).symm.trans
      ((congrArg ((overVertex.forget _).app m) (congrArg Subtype.val e)).trans (h z')))
  · rintro ⟨⟨⟨σ, t, s, hs₁, hs₂⟩, hlast⟩, hs⟩
    obtain rfl : t = stdSimplex.objEquiv.symm (lastTime m.unop) := stdSimplex.ext _ _ fun i ↦ by
      induction i using Fin.lastCases with
      | last =>
        refine Eq.trans ?_ (lastTime_last m.unop).symm
        exact congrArg (fun z ↦ stdSimplex.asOrderHom z.time 0) hlast
      | cast i => exact (hs i).trans (lastTime_castSucc m.unop i).symm
    refine ⟨⟨(⟨σ, congrArg (fun z ↦ z.base) hlast⟩,
      s (overVertex.initialFace m.unop).op fun i ↦ lastTime_castSucc m.unop i),
      (hs₁ _ _).symm⟩, Subtype.ext (Subtype.ext (Simplex.eq_of rfl rfl fun k g h h' ↦ ?_))⟩
    refine (hs₂ (overVertex.initialFace m.unop).op (avoidLast g (ne_last.{u} g h)) _ ?_).trans ?_
    · rwa [initialFace_avoidLast]
    · congr 1
      exact initialFace_avoidLast g (ne_last.{u} g h)

end Slice

end mapCollage

end SSet
