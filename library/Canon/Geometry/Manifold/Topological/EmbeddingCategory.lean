import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.CompactOpen
import Mathlib.CategoryTheory.InducedCategory
import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Data.Finset.Sum


open CategoryTheory MonoidalCategory Manifold Topology TopologicalSpace
open scoped ContDiff

noncomputable section

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local macro "sum_cases" : tactic =>
  `(tactic| (intros; ext x; repeat' (first | rfl | rcases x with x | x)))

namespace TopologicalSpace

def HasFiniteGoodCover (X : Type*) [TopologicalSpace X] (P : Opens X → Prop) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (U : ι → Opens X), iSup U = ⊤ ∧
    ∀ S : Finset ι, S.Nonempty → ((S.inf U : Opens X) : Set X).Nonempty → P (S.inf U)

def IsFinitaryManifold (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  T2Space X ∧ HasFiniteGoodCover X fun V ↦ Nonempty (V ≃ₜ 𝔼 n)

def IsFinitaryManifoldWithBoundary (n : ℕ) [NeZero n] (X : Type*) [TopologicalSpace X] : Prop :=
  T2Space X ∧
    HasFiniteGoodCover X fun V ↦ Nonempty (V ≃ₜ 𝔼 n) ∨ Nonempty (V ≃ₜ EuclideanHalfSpace n)

namespace Opens

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def inl (V : Opens X) : Opens (X ⊕ Y) := ⟨Sum.inl '' V, isOpenMap_inl _ V.2⟩

def inr (V : Opens Y) : Opens (X ⊕ Y) := ⟨Sum.inr '' V, isOpenMap_inr _ V.2⟩


theorem mem_finset_inf {ι : Type*} {S : Finset ι} {U : ι → Opens X} {x : X} :
    x ∈ S.inf U ↔ ∀ i ∈ S, x ∈ U i := by
  rw [← SetLike.mem_coe, Opens.coe_finset_inf, Finset.inf_eq_iInf]
  simp only [Function.comp_apply, Set.iInf_eq_iInter, Set.mem_iInter, SetLike.mem_coe]

theorem iSup_sumElim_inl_inr {ι κ : Type*} {U : ι → Opens X} {V : κ → Opens Y}
    (hU : iSup U = ⊤) (hV : iSup V = ⊤) :
    iSup (Sum.elim (fun i ↦ (U i).inl) fun j ↦ (V j).inr) = ⊤ := by
  rw [eq_top_iff]
  rintro (x | y) -
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU.ge (Set.mem_univ x))
    exact Opens.mem_iSup.2 ⟨.inl i, x, hi, rfl⟩
  · obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (hV.ge (Set.mem_univ y))
    exact Opens.mem_iSup.2 ⟨.inr j, y, hj, rfl⟩

theorem finsetInf_sumElim_inl_inr {ι κ : Type*} (U : ι → Opens X) (V : κ → Opens Y)
    (S : Finset (ι ⊕ κ)) (hS : S.Nonempty)
    (hne : ((S.inf (Sum.elim (fun i ↦ (U i).inl) fun j ↦ (V j).inr) : Opens (X ⊕ Y)) :
      Set (X ⊕ Y)).Nonempty) :
    (S.toLeft.Nonempty ∧ ((S.toLeft.inf U : Opens X) : Set X).Nonempty ∧
        S.inf (Sum.elim (fun i ↦ (U i).inl) fun j ↦ (V j).inr) = (S.toLeft.inf U).inl) ∨
      (S.toRight.Nonempty ∧ ((S.toRight.inf V : Opens Y) : Set Y).Nonempty ∧
        S.inf (Sum.elim (fun i ↦ (U i).inl) fun j ↦ (V j).inr) = (S.toRight.inf V).inr) := by
  set W := Sum.elim (fun i ↦ (U i).inl) fun j ↦ (V j).inr
  obtain ⟨p, hp⟩ := hne
  have hpW : ∀ s ∈ S, p ∈ W s := mem_finset_inf.1 hp
  obtain ⟨s₀, hs₀⟩ := hS
  rcases p with x | y
  · have hr : ∀ s ∈ S, ∃ i, s = .inl i := by
      rintro (i | j) hs
      · exact ⟨i, rfl⟩
      · obtain ⟨_, _, h⟩ := hpW _ hs
        exact (Sum.inr_ne_inl h).elim
    have heq : S.inf W = (S.toLeft.inf U).inl := by
      ext z
      simp only [SetLike.mem_coe, mem_finset_inf]
      constructor
      · intro hz
        obtain ⟨i, rfl⟩ := hr s₀ hs₀
        obtain ⟨z', -, rfl⟩ := hz _ hs₀
        refine ⟨z', mem_finset_inf.2 fun i hi ↦ ?_, rfl⟩
        obtain ⟨_, h, he⟩ := hz _ (Finset.mem_toLeft.1 hi)
        exact Sum.inl_injective he ▸ h
      · rintro ⟨z', hz', rfl⟩ s hs
        obtain ⟨i, rfl⟩ := hr s hs
        exact ⟨z', mem_finset_inf.1 hz' i (Finset.mem_toLeft.2 hs), rfl⟩
    obtain ⟨i, rfl⟩ := hr s₀ hs₀
    refine .inl ⟨⟨i, Finset.mem_toLeft.2 hs₀⟩, ?_, heq⟩
    rw [heq] at hp
    obtain ⟨x', hx', -⟩ := hp
    exact ⟨x', hx'⟩
  · have hr : ∀ s ∈ S, ∃ j, s = .inr j := by
      rintro (i | j) hs
      · obtain ⟨_, _, h⟩ := hpW _ hs
        exact (Sum.inl_ne_inr h).elim
      · exact ⟨j, rfl⟩
    have heq : S.inf W = (S.toRight.inf V).inr := by
      ext z
      simp only [SetLike.mem_coe, mem_finset_inf]
      constructor
      · intro hz
        obtain ⟨j, rfl⟩ := hr s₀ hs₀
        obtain ⟨z', -, rfl⟩ := hz _ hs₀
        refine ⟨z', mem_finset_inf.2 fun j hj ↦ ?_, rfl⟩
        obtain ⟨_, h, he⟩ := hz _ (Finset.mem_toRight.1 hj)
        exact Sum.inr_injective he ▸ h
      · rintro ⟨z', hz', rfl⟩ s hs
        obtain ⟨j, rfl⟩ := hr s hs
        exact ⟨z', mem_finset_inf.1 hz' j (Finset.mem_toRight.2 hs), rfl⟩
    obtain ⟨j, rfl⟩ := hr s₀ hs₀
    refine .inr ⟨⟨j, Finset.mem_toRight.2 hs₀⟩, ?_, heq⟩
    rw [heq] at hp
    obtain ⟨y', hy', -⟩ := hp
    exact ⟨y', hy'⟩


def inlHomeomorph (V : Opens X) : V ≃ₜ (V.inl : Opens (X ⊕ Y)) :=
  (IsOpenEmbedding.inl.isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr (by rw [Set.range_comp, Subtype.range_coe]; rfl))

def inrHomeomorph (V : Opens Y) : V ≃ₜ (V.inr : Opens (X ⊕ Y)) :=
  (IsOpenEmbedding.inr.isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr (by rw [Set.range_comp, Subtype.range_coe]; rfl))

end Opens

end TopologicalSpace


theorem Topology.IsOpenEmbedding.sumMap {X Y Z W : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W] {f : X → Y} {g : Z → W}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) : IsOpenEmbedding (Sum.map f g) :=
  .of_continuous_injective_isOpenMap (hf.continuous.sumMap hg.continuous)
    (Sum.map_injective.2 ⟨hf.injective, hg.injective⟩) (hf.isOpenMap.sumMap hg.isOpenMap)


structure TopMfld (n : ℕ) where
  carrier : Type
  [str : TopologicalSpace carrier]
  isFinitaryManifold : IsFinitaryManifold n carrier

namespace TopMfld

variable {n : ℕ}

attribute [instance] str

instance : CoeSort (TopMfld n) Type := ⟨carrier⟩

instance instCategory : Category (TopMfld n) where
  Hom M N := {f : C(M, N) // IsOpenEmbedding f}
  id M := ⟨ContinuousMap.id M, IsOpenEmbedding.id⟩
  comp f g := ⟨g.1.comp f.1, g.2.comp f.2⟩

instance instFunLike (M N : TopMfld n) : FunLike (M ⟶ N) M N where
  coe f := f.1
  coe_injective _ _ h := Subtype.ext (ContinuousMap.ext (congrFun h))

instance instConcreteCategory : ConcreteCategory (TopMfld n) (· ⟶ ·) where
  hom f := f
  ofHom f := f


@[ext]
theorem hom_ext {M N : TopMfld n} {f g : M ⟶ N} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h


def homMk {M N : TopMfld n} (f : M → N) (hf : IsOpenEmbedding f) : M ⟶ N :=
  ⟨⟨f, hf.continuous⟩, hf⟩


@[simp]
theorem coe_homMk {M N : TopMfld n} (f : M → N) (hf : IsOpenEmbedding f) : ⇑(homMk f hf) = f :=
  rfl


instance instTopologicalSpaceHom (M N : TopMfld n) : TopologicalSpace (M ⟶ N) :=
  inferInstanceAs (TopologicalSpace {f : C(M, N) // IsOpenEmbedding f})

def isoOfHomeomorph {M N : TopMfld n} (e : M ≃ₜ N) : M ≅ N where
  hom := homMk e e.isOpenEmbedding
  inv := homMk e.symm e.symm.isOpenEmbedding
  hom_inv_id := by ext; exact e.symm_apply_apply _
  inv_hom_id := by ext; exact e.apply_symm_apply _

def sum (M N : TopMfld n) : TopMfld n where
  carrier := M ⊕ N
  isFinitaryManifold := by
    have := M.isFinitaryManifold.1; have := N.isFinitaryManifold.1
    obtain ⟨ι, _, U, hU, hUP⟩ := M.isFinitaryManifold.2
    obtain ⟨κ, _, V, hV, hVQ⟩ := N.isFinitaryManifold.2
    refine ⟨inferInstance, ι ⊕ κ, inferInstance, _, Opens.iSup_sumElim_inl_inr hU hV,
      fun S hS hne ↦ ?_⟩
    rcases Opens.finsetInf_sumElim_inl_inr U V S hS hne with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨e⟩ := hUP _ h1 h2
      exact h3 ▸ ⟨(Opens.inlHomeomorph _).symm.trans e⟩
    · obtain ⟨e⟩ := hVQ _ h1 h2
      exact h3 ▸ ⟨(Opens.inrHomeomorph _).symm.trans e⟩

def empty (n : ℕ) : TopMfld n :=
  ⟨Empty, inferInstance, Empty, inferInstance, Empty.elim, SetLike.ext fun x ↦ isEmptyElim x,
    fun S hS ↦ (hS.ne_empty S.eq_empty_of_isEmpty).elim⟩

instance instMonoidalCategory : MonoidalCategory (TopMfld n) where
  tensorObj := sum
  whiskerLeft _ _ _ f := homMk (Sum.map id f) (IsOpenEmbedding.id.sumMap f.2)
  whiskerRight f _ := homMk (Sum.map f id) (f.2.sumMap IsOpenEmbedding.id)
  tensorHom f g := homMk (Sum.map f g) (f.2.sumMap g.2)
  tensorUnit := empty n
  associator M N P := isoOfHomeomorph (Homeomorph.sumAssoc M N P)
  leftUnitor M := isoOfHomeomorph (Homeomorph.emptySum M Empty)
  rightUnitor M := isoOfHomeomorph (Homeomorph.sumEmpty M Empty)
  tensorHom_def := by sum_cases
  id_tensorHom_id := by sum_cases
  tensorHom_comp_tensorHom := by sum_cases
  whiskerLeft_id := by sum_cases
  id_whiskerRight := by sum_cases
  associator_naturality := by sum_cases
  leftUnitor_naturality := by sum_cases
  rightUnitor_naturality := by sum_cases
  pentagon := by sum_cases
  triangle := by sum_cases

instance instSymmetricCategory : SymmetricCategory (TopMfld n) where
  braiding M N := isoOfHomeomorph (Homeomorph.sumComm M N)
  braiding_naturality_right := by sum_cases
  braiding_naturality_left := by sum_cases
  hexagon_forward := by sum_cases
  hexagon_reverse := by sum_cases
  symmetry := by sum_cases

abbrev euclidean (n : ℕ) : TopMfld n where
  carrier := 𝔼 n
  isFinitaryManifold := ⟨inferInstance, Unit, inferInstance, fun _ ↦ ⊤, iSup_const, fun S _ _ ↦ by
    rw [show S.inf (fun _ ↦ ⊤) = ⊤ from eq_top_iff.2 (Finset.le_inf fun _ _ ↦ le_rfl)]
    exact ⟨Homeomorph.Set.univ _⟩⟩

abbrev Euc (n : ℕ) : Type := InducedCategory (TopMfld n) fun _ : Unit ↦ euclidean n

instance instTopologicalSpaceEucHom (X Y : Euc n) : TopologicalSpace (X ⟶ Y) :=
  TopologicalSpace.induced InducedCategory.Hom.hom inferInstance

end TopMfld

structure TopMfldBd (n : ℕ) [NeZero n] where
  carrier : Type
  [str : TopologicalSpace carrier]
  isFinitaryManifoldWithBoundary : IsFinitaryManifoldWithBoundary n carrier

namespace TopMfldBd

variable {n : ℕ} [NeZero n]

attribute [instance] str

instance : CoeSort (TopMfldBd n) Type := ⟨carrier⟩

instance instCategory : Category (TopMfldBd n) where
  Hom M N := {f : C(M, N) // IsOpenEmbedding f}
  id M := ⟨ContinuousMap.id M, IsOpenEmbedding.id⟩
  comp f g := ⟨g.1.comp f.1, g.2.comp f.2⟩

instance instFunLike (M N : TopMfldBd n) : FunLike (M ⟶ N) M N where
  coe f := f.1
  coe_injective _ _ h := Subtype.ext (ContinuousMap.ext (congrFun h))

instance instConcreteCategory : ConcreteCategory (TopMfldBd n) (· ⟶ ·) where
  hom f := f
  ofHom f := f


@[ext]
theorem hom_ext {M N : TopMfldBd n} {f g : M ⟶ N} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h


def homMk {M N : TopMfldBd n} (f : M → N) (hf : IsOpenEmbedding f) : M ⟶ N :=
  ⟨⟨f, hf.continuous⟩, hf⟩


@[simp]
theorem coe_homMk {M N : TopMfldBd n} (f : M → N) (hf : IsOpenEmbedding f) :
    ⇑(homMk f hf) = f :=
  rfl


instance instTopologicalSpaceHom (M N : TopMfldBd n) : TopologicalSpace (M ⟶ N) :=
  inferInstanceAs (TopologicalSpace {f : C(M, N) // IsOpenEmbedding f})

def isoOfHomeomorph {M N : TopMfldBd n} (e : M ≃ₜ N) : M ≅ N where
  hom := homMk e e.isOpenEmbedding
  inv := homMk e.symm e.symm.isOpenEmbedding
  hom_inv_id := by ext; exact e.symm_apply_apply _
  inv_hom_id := by ext; exact e.apply_symm_apply _

def sum (M N : TopMfldBd n) : TopMfldBd n where
  carrier := M ⊕ N
  isFinitaryManifoldWithBoundary := by
    have := M.isFinitaryManifoldWithBoundary.1; have := N.isFinitaryManifoldWithBoundary.1
    obtain ⟨ι, _, U, hU, hUP⟩ := M.isFinitaryManifoldWithBoundary.2
    obtain ⟨κ, _, V, hV, hVQ⟩ := N.isFinitaryManifoldWithBoundary.2
    refine ⟨inferInstance, ι ⊕ κ, inferInstance, _, Opens.iSup_sumElim_inl_inr hU hV,
      fun S hS hne ↦ ?_⟩
    rcases Opens.finsetInf_sumElim_inl_inr U V S hS hne with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact h3 ▸ (hUP _ h1 h2).imp (fun ⟨e⟩ ↦ ⟨(Opens.inlHomeomorph _).symm.trans e⟩)
        fun ⟨e⟩ ↦ ⟨(Opens.inlHomeomorph _).symm.trans e⟩
    · exact h3 ▸ (hVQ _ h1 h2).imp (fun ⟨e⟩ ↦ ⟨(Opens.inrHomeomorph _).symm.trans e⟩)
        fun ⟨e⟩ ↦ ⟨(Opens.inrHomeomorph _).symm.trans e⟩

def empty (n : ℕ) [NeZero n] : TopMfldBd n :=
  ⟨Empty, inferInstance, Empty, inferInstance, Empty.elim, SetLike.ext fun x ↦ isEmptyElim x,
    fun S hS ↦ (hS.ne_empty S.eq_empty_of_isEmpty).elim⟩

instance instMonoidalCategory : MonoidalCategory (TopMfldBd n) where
  tensorObj := sum
  whiskerLeft _ _ _ f := homMk (Sum.map id f) (IsOpenEmbedding.id.sumMap f.2)
  whiskerRight f _ := homMk (Sum.map f id) (f.2.sumMap IsOpenEmbedding.id)
  tensorHom f g := homMk (Sum.map f g) (f.2.sumMap g.2)
  tensorUnit := empty n
  associator M N P := isoOfHomeomorph (Homeomorph.sumAssoc M N P)
  leftUnitor M := isoOfHomeomorph (Homeomorph.emptySum M Empty)
  rightUnitor M := isoOfHomeomorph (Homeomorph.sumEmpty M Empty)
  tensorHom_def := by sum_cases
  id_tensorHom_id := by sum_cases
  tensorHom_comp_tensorHom := by sum_cases
  whiskerLeft_id := by sum_cases
  id_whiskerRight := by sum_cases
  associator_naturality := by sum_cases
  leftUnitor_naturality := by sum_cases
  rightUnitor_naturality := by sum_cases
  pentagon := by sum_cases
  triangle := by sum_cases

instance instSymmetricCategory : SymmetricCategory (TopMfldBd n) where
  braiding M N := isoOfHomeomorph (Homeomorph.sumComm M N)
  braiding_naturality_right := by sum_cases
  braiding_naturality_left := by sum_cases
  hexagon_forward := by sum_cases
  hexagon_reverse := by sum_cases
  symmetry := by sum_cases

end TopMfldBd

section SumManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M']
  [ChartedSpace H M'] {N N' : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace N'] [ChartedSpace H' N'] {k : WithTop ℕ∞}


theorem IsLocalDiffeomorph.sumMap_inl {f : M → N} {g : M' → N'}
    (hf : IsLocalDiffeomorph I J k f) (hg : ContMDiff I J k g) (x : M) :
    IsLocalDiffeomorphAt I J k (Sum.map f g) (.inl x) := by
  obtain ⟨Φ, hx, hfΦ⟩ := hf x
  let π : N ⊕ N' → N := Sum.elim id fun _ ↦ f x
  have hπ : ContMDiff J J k π := contMDiff_id.sumElim contMDiff_const
  refine ⟨{ toFun := Sum.map f g
            invFun := Sum.inl ∘ Φ.invFun ∘ π
            source := Sum.inl '' Φ.source
            target := Sum.inl '' Φ.target
            map_source' := ?_
            map_target' := ?_
            left_inv' := ?_
            right_inv' := ?_
            open_source := isOpenMap_inl _ Φ.open_source
            open_target := isOpenMap_inl _ Φ.open_target
            contMDiffOn_toFun := (hf.contMDiff.sumMap hg).contMDiffOn
            contMDiffOn_invFun := ContMDiff.inl.comp_contMDiffOn
              (Φ.contMDiffOn_invFun.comp hπ.contMDiffOn ?_) }, ⟨x, hx, rfl⟩, fun _ _ ↦ rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨f y, hfΦ hy ▸ Φ.map_source hy, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨Φ.invFun y, Φ.map_target' hy, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    change Sum.inl (Φ.invFun (f y)) = Sum.inl y
    rw [hfΦ hy]
    exact congrArg Sum.inl (Φ.left_inv' hy)
  · rintro _ ⟨y, hy, rfl⟩
    change Sum.inl (f (Φ.invFun y)) = Sum.inl y
    rw [hfΦ (Φ.map_target' hy)]
    exact congrArg Sum.inl (Φ.right_inv' hy)
  · rintro _ ⟨y, hy, rfl⟩
    exact hy

theorem IsLocalDiffeomorph.sumMap {f : M → N} {g : M' → N'}
    (hf : IsLocalDiffeomorph I J k f) (hg : IsLocalDiffeomorph I J k g) :
    IsLocalDiffeomorph I J k (Sum.map f g) := by
  rintro (x | x)
  · exact hf.sumMap_inl hg.contMDiff x
  · have h : Sum.map f g = Sum.swap ∘ Sum.map g f ∘ Sum.swap := by
      funext p; rcases p with p | p <;> rfl
    rw [h]
    exact (((Diffeomorph.sumComm I M k M').isLocalDiffeomorph _).comp _ _
      (hg.sumMap_inl hf.contMDiff x)).comp _ _
        ((Diffeomorph.sumComm J N' k N).isLocalDiffeomorph _)


def TopologicalSpace.Opens.inlDiffeomorph (V : Opens M) (x : M) :
    V ≃ₘ^∞⟮I, I⟯ (V.inl : Opens (M ⊕ M')) where
  toFun v := ⟨.inl v, v, v.2, rfl⟩
  invFun w := ⟨Sum.elim id (fun _ ↦ x) w.1, by obtain ⟨_, y, hy, rfl⟩ := w; exact hy⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨_, y, hy, rfl⟩; rfl
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).1 <| by
    exact ContMDiff.inl.comp contMDiff_subtype_val
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).1 <| by
    exact (contMDiff_id.sumElim contMDiff_const).comp contMDiff_subtype_val

def TopologicalSpace.Opens.inrDiffeomorph (V : Opens M') (x : M') :
    V ≃ₘ^∞⟮I, I⟯ (V.inr : Opens (M ⊕ M')) where
  toFun v := ⟨.inr v, v, v.2, rfl⟩
  invFun w := ⟨Sum.elim (fun _ ↦ x) id w.1, by obtain ⟨_, y, hy, rfl⟩ := w; exact hy⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨_, y, hy, rfl⟩; rfl
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).1 <| by
    exact ContMDiff.inr.comp contMDiff_subtype_val
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).1 <| by
    exact (contMDiff_const.sumElim contMDiff_id).comp contMDiff_subtype_val

end SumManifold

namespace Manifold

@[nolint unusedArguments]
def IsFinitary (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (𝔼 n) M]
    [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] : Prop :=
  HasFiniteGoodCover M fun V ↦ Nonempty (V ≃ₘ^∞⟮𝓘(ℝ, 𝔼 n), 𝓘(ℝ, 𝔼 n)⟯ 𝔼 n)

@[nolint unusedArguments]
def IsFinitaryWithBoundary (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] : Prop :=
  HasFiniteGoodCover M fun V ↦ Nonempty (V ≃ₘ^∞⟮𝓡∂ n, 𝓘(ℝ, 𝔼 n)⟯ 𝔼 n) ∨
    Nonempty (V ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ EuclideanHalfSpace n)

end Manifold

structure SmoothMfld (n : ℕ) where
  carrier : Type
  [str : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [charted : ChartedSpace (𝔼 n) carrier]
  [smooth : IsManifold 𝓘(ℝ, 𝔼 n) ∞ carrier]
  isFinitary : IsFinitary n carrier

namespace SmoothMfld

variable {n : ℕ}

attribute [instance] str t2 charted smooth

instance instCategory : Category (SmoothMfld n) where
  Hom M N := {f : M.carrier → N.carrier //
    IsOpenEmbedding f ∧ IsLocalDiffeomorph 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ f}
  id M := ⟨id, IsOpenEmbedding.id, (Diffeomorph.refl _ M.carrier ∞).isLocalDiffeomorph⟩
  comp f g := ⟨g.1 ∘ f.1, g.2.1.comp f.2.1, fun x ↦ (f.2.2 x).comp _ _ (g.2.2 (f.1 x))⟩

instance instFunLike (M N : SmoothMfld n) : FunLike (M ⟶ N) M.carrier N.carrier where
  coe f := f.1
  coe_injective _ _ h := Subtype.ext h

instance instConcreteCategory : ConcreteCategory (SmoothMfld n) (· ⟶ ·) where
  hom f := f
  ofHom f := f


@[ext]
theorem hom_ext {M N : SmoothMfld n} {f g : M ⟶ N} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h


def homMk {M N : SmoothMfld n} (f : M.carrier → N.carrier) (hf : IsOpenEmbedding f)
    (hf' : IsLocalDiffeomorph 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ f) : M ⟶ N :=
  ⟨f, hf, hf'⟩


@[simp]
theorem coe_homMk {M N : SmoothMfld n} (f : M.carrier → N.carrier) (hf : IsOpenEmbedding f)
    (hf' : IsLocalDiffeomorph 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ f) : ⇑(homMk f hf hf') = f :=
  rfl


def isoOfDiffeomorph {M N : SmoothMfld n}
    (e : M.carrier ≃ₘ^∞⟮𝓘(ℝ, 𝔼 n), 𝓘(ℝ, 𝔼 n)⟯ N.carrier) : M ≅ N where
  hom := homMk e e.toHomeomorph.isOpenEmbedding e.isLocalDiffeomorph
  inv := homMk e.symm e.symm.toHomeomorph.isOpenEmbedding e.symm.isLocalDiffeomorph
  hom_inv_id := by ext; exact e.symm_apply_apply _
  inv_hom_id := by ext; exact e.apply_symm_apply _

def sum (M N : SmoothMfld n) : SmoothMfld n where
  carrier := M.carrier ⊕ N.carrier
  isFinitary := by
    obtain ⟨ι, _, U, hU, hUP⟩ := M.isFinitary
    obtain ⟨κ, _, V, hV, hVQ⟩ := N.isFinitary
    refine ⟨ι ⊕ κ, inferInstance, _, Opens.iSup_sumElim_inl_inr hU hV, fun S hS hne ↦ ?_⟩
    rcases Opens.finsetInf_sumElim_inl_inr U V S hS hne with
      ⟨h1, ⟨x, hx⟩, h3⟩ | ⟨h1, ⟨x, hx⟩, h3⟩
    · obtain ⟨e⟩ := hUP _ h1 ⟨x, hx⟩
      exact h3 ▸ ⟨((S.toLeft.inf U).inlDiffeomorph x).symm.trans e⟩
    · obtain ⟨e⟩ := hVQ _ h1 ⟨x, hx⟩
      exact h3 ▸ ⟨((S.toRight.inf V).inrDiffeomorph x).symm.trans e⟩

def empty (n : ℕ) : SmoothMfld n where
  carrier := Empty
  charted := ChartedSpace.empty _ _
  isFinitary := ⟨Empty, inferInstance, Empty.elim, SetLike.ext fun x ↦ isEmptyElim x,
    fun S hS ↦ (hS.ne_empty S.eq_empty_of_isEmpty).elim⟩

instance instMonoidalCategory : MonoidalCategory (SmoothMfld n) where
  tensorObj := sum
  whiskerLeft M _ _ f := homMk (Sum.map id f) (IsOpenEmbedding.id.sumMap f.2.1)
    ((Diffeomorph.refl _ M.carrier ∞).isLocalDiffeomorph.sumMap f.2.2)
  whiskerRight f M := homMk (Sum.map f id) (f.2.1.sumMap IsOpenEmbedding.id)
    (f.2.2.sumMap (Diffeomorph.refl _ M.carrier ∞).isLocalDiffeomorph)
  tensorHom f g := homMk (Sum.map f g) (f.2.1.sumMap g.2.1) (f.2.2.sumMap g.2.2)
  tensorUnit := empty n
  associator M N P := isoOfDiffeomorph (Diffeomorph.sumAssoc _ M.carrier ∞ N.carrier P.carrier)
  leftUnitor M :=
    have : IsEmpty (empty n).carrier := inferInstanceAs (IsEmpty Empty)
    isoOfDiffeomorph ((Diffeomorph.sumComm _ (empty n).carrier ∞ M.carrier).trans
      (Diffeomorph.sumEmpty _ M.carrier ∞))
  rightUnitor M :=
    have : IsEmpty (empty n).carrier := inferInstanceAs (IsEmpty Empty)
    isoOfDiffeomorph (Diffeomorph.sumEmpty _ M.carrier ∞)
  tensorHom_def := by sum_cases
  id_tensorHom_id := by sum_cases
  tensorHom_comp_tensorHom := by sum_cases
  whiskerLeft_id := by sum_cases
  id_whiskerRight := by sum_cases
  associator_naturality := by sum_cases
  leftUnitor_naturality := by sum_cases
  rightUnitor_naturality := by sum_cases
  pentagon := by sum_cases
  triangle := by sum_cases

instance instSymmetricCategory : SymmetricCategory (SmoothMfld n) where
  braiding M N := isoOfDiffeomorph (Diffeomorph.sumComm _ M.carrier ∞ N.carrier)
  braiding_naturality_right := by sum_cases
  braiding_naturality_left := by sum_cases
  hexagon_forward := by sum_cases
  hexagon_reverse := by sum_cases
  symmetry := by sum_cases

abbrev euclidean (n : ℕ) : SmoothMfld n where
  carrier := 𝔼 n
  isFinitary := ⟨Unit, inferInstance, fun _ ↦ ⊤, iSup_const, fun S _ _ ↦ by
    rw [show S.inf (fun _ ↦ ⊤) = ⊤ from eq_top_iff.2 (Finset.le_inf fun _ _ ↦ le_rfl)]
    exact ⟨{ toEquiv := (Homeomorph.Set.univ _).toEquiv
             contMDiff_toFun := contMDiff_subtype_val
             contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff (⊤ : Opens (𝔼 n))
               (Homeomorph.Set.univ (𝔼 n)).symm).1 contMDiff_id }⟩⟩

abbrev Euc (n : ℕ) : Type := InducedCategory (SmoothMfld n) fun _ : Unit ↦ euclidean n

end SmoothMfld

structure SmoothMfldBd (n : ℕ) [NeZero n] where
  carrier : Type
  [str : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [charted : ChartedSpace (EuclideanHalfSpace n) carrier]
  [smooth : IsManifold (𝓡∂ n) ∞ carrier]
  isFinitary : IsFinitaryWithBoundary n carrier

namespace SmoothMfldBd

variable {n : ℕ} [NeZero n]

attribute [instance] str t2 charted smooth

instance instCategory : Category (SmoothMfldBd n) where
  Hom M N := {f : M.carrier → N.carrier //
    IsOpenEmbedding f ∧ IsLocalDiffeomorph (𝓡∂ n) (𝓡∂ n) ∞ f}
  id M := ⟨id, IsOpenEmbedding.id, (Diffeomorph.refl _ M.carrier ∞).isLocalDiffeomorph⟩
  comp f g := ⟨g.1 ∘ f.1, g.2.1.comp f.2.1, fun x ↦ (f.2.2 x).comp _ _ (g.2.2 (f.1 x))⟩

instance instFunLike (M N : SmoothMfldBd n) : FunLike (M ⟶ N) M.carrier N.carrier where
  coe f := f.1
  coe_injective _ _ h := Subtype.ext h

instance instConcreteCategory : ConcreteCategory (SmoothMfldBd n) (· ⟶ ·) where
  hom f := f
  ofHom f := f


@[ext]
theorem hom_ext {M N : SmoothMfldBd n} {f g : M ⟶ N} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h


def homMk {M N : SmoothMfldBd n} (f : M.carrier → N.carrier) (hf : IsOpenEmbedding f)
    (hf' : IsLocalDiffeomorph (𝓡∂ n) (𝓡∂ n) ∞ f) : M ⟶ N :=
  ⟨f, hf, hf'⟩


@[simp]
theorem coe_homMk {M N : SmoothMfldBd n} (f : M.carrier → N.carrier) (hf : IsOpenEmbedding f)
    (hf' : IsLocalDiffeomorph (𝓡∂ n) (𝓡∂ n) ∞ f) : ⇑(homMk f hf hf') = f :=
  rfl


def isoOfDiffeomorph {M N : SmoothMfldBd n} (e : M.carrier ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ N.carrier) :
    M ≅ N where
  hom := homMk e e.toHomeomorph.isOpenEmbedding e.isLocalDiffeomorph
  inv := homMk e.symm e.symm.toHomeomorph.isOpenEmbedding e.symm.isLocalDiffeomorph
  hom_inv_id := by ext; exact e.symm_apply_apply _
  inv_hom_id := by ext; exact e.apply_symm_apply _

def sum (M N : SmoothMfldBd n) : SmoothMfldBd n where
  carrier := M.carrier ⊕ N.carrier
  isFinitary := by
    obtain ⟨ι, _, U, hU, hUP⟩ := M.isFinitary
    obtain ⟨κ, _, V, hV, hVQ⟩ := N.isFinitary
    refine ⟨ι ⊕ κ, inferInstance, _, Opens.iSup_sumElim_inl_inr hU hV, fun S hS hne ↦ ?_⟩
    rcases Opens.finsetInf_sumElim_inl_inr U V S hS hne with
      ⟨h1, ⟨x, hx⟩, h3⟩ | ⟨h1, ⟨x, hx⟩, h3⟩
    · let W := S.toLeft.inf U
      exact h3 ▸ (hUP _ h1 ⟨x, hx⟩).imp (fun ⟨e⟩ ↦ ⟨(W.inlDiffeomorph x).symm.trans e⟩)
        fun ⟨e⟩ ↦ ⟨(W.inlDiffeomorph x).symm.trans e⟩
    · let W := S.toRight.inf V
      exact h3 ▸ (hVQ _ h1 ⟨x, hx⟩).imp (fun ⟨e⟩ ↦ ⟨(W.inrDiffeomorph x).symm.trans e⟩)
        fun ⟨e⟩ ↦ ⟨(W.inrDiffeomorph x).symm.trans e⟩

def empty (n : ℕ) [NeZero n] : SmoothMfldBd n where
  carrier := Empty
  charted := ChartedSpace.empty _ _
  isFinitary := ⟨Empty, inferInstance, Empty.elim, SetLike.ext fun x ↦ isEmptyElim x,
    fun S hS ↦ (hS.ne_empty S.eq_empty_of_isEmpty).elim⟩

instance instMonoidalCategory : MonoidalCategory (SmoothMfldBd n) where
  tensorObj := sum
  whiskerLeft M _ _ f := homMk (Sum.map id f) (IsOpenEmbedding.id.sumMap f.2.1)
    ((Diffeomorph.refl _ M.carrier ∞).isLocalDiffeomorph.sumMap f.2.2)
  whiskerRight f M := homMk (Sum.map f id) (f.2.1.sumMap IsOpenEmbedding.id)
    (f.2.2.sumMap (Diffeomorph.refl _ M.carrier ∞).isLocalDiffeomorph)
  tensorHom f g := homMk (Sum.map f g) (f.2.1.sumMap g.2.1) (f.2.2.sumMap g.2.2)
  tensorUnit := empty n
  associator M N P := isoOfDiffeomorph (Diffeomorph.sumAssoc _ M.carrier ∞ N.carrier P.carrier)
  leftUnitor M :=
    have : IsEmpty (empty n).carrier := inferInstanceAs (IsEmpty Empty)
    isoOfDiffeomorph ((Diffeomorph.sumComm _ (empty n).carrier ∞ M.carrier).trans
      (Diffeomorph.sumEmpty _ M.carrier ∞))
  rightUnitor M :=
    have : IsEmpty (empty n).carrier := inferInstanceAs (IsEmpty Empty)
    isoOfDiffeomorph (Diffeomorph.sumEmpty _ M.carrier ∞)
  tensorHom_def := by sum_cases
  id_tensorHom_id := by sum_cases
  tensorHom_comp_tensorHom := by sum_cases
  whiskerLeft_id := by sum_cases
  id_whiskerRight := by sum_cases
  associator_naturality := by sum_cases
  leftUnitor_naturality := by sum_cases
  rightUnitor_naturality := by sum_cases
  pentagon := by sum_cases
  triangle := by sum_cases

instance instSymmetricCategory : SymmetricCategory (SmoothMfldBd n) where
  braiding M N := isoOfDiffeomorph (Diffeomorph.sumComm _ M.carrier ∞ N.carrier)
  braiding_naturality_right := by sum_cases
  braiding_naturality_left := by sum_cases
  hexagon_forward := by sum_cases
  hexagon_reverse := by sum_cases
  symmetry := by sum_cases

end SmoothMfldBd
