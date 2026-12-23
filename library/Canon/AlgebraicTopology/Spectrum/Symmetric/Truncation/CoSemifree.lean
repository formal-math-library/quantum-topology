import Canon.AlgebraicTopology.Spectrum.Symmetric.Truncation
import Mathlib.GroupTheory.Perm.Fin


open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace SSet.SymmetricSpectrum

abbrev sphereCube (k : ℕ) : SSet.{u} := piLevel (Fin k) fun _ => Δ[1]

def FatBoundary {k : ℕ} {i : SimplexCategoryᵒᵖ} (v : (sphereCube.{u} k).obj i) : Prop :=
  ¬∀ c, CubeInterior i (v c)

def EquivSphereMapSimplex {G : Type} [Monoid G] (L : Under (𝟙_ (Action SSet.{u} G))) (k : ℕ)
    (ι : Equiv.Perm (Fin k) →* G) (j : SimplexCategoryᵒᵖ) : Type u :=
  {f : SSet.stdSimplex.obj j.unop ⊗ sphereCube.{u} k ⟶ L.right.V //
    (∀ i (y : (SSet.stdSimplex.obj j.unop : SSet.{u}).obj i) (v : (sphereCube.{u} k).obj i),
      FatBoundary v → f.app i (y, v) = L.hom.hom.app i PUnit.unit) ∧
    ∀ (π : Equiv.Perm (Fin k)) i (y : (SSet.stdSimplex.obj j.unop : SSet.{u}).obj i)
      (v : (sphereCube.{u} k).obj i),
      f.app i (y, fun c => v (π.symm c)) = (L.right.ρ (ι π)).app i (f.app i (y, v))}

def equivariantSphereMap {G : Type} [Monoid G] (L : Under (𝟙_ (Action SSet.{u} G))) (k : ℕ)
    (ι : Equiv.Perm (Fin k) →* G) : SSet.{u} where
  obj j := EquivSphereMapSimplex L k ι j
  map {j j'} θ := TypeCat.ofHom fun f =>
    ⟨(SSet.stdSimplex.map θ.unop ▷ sphereCube.{u} k) ≫ f.1,
      fun i y v hv => f.2.1 i _ v hv, fun π i y v => f.2.2 π i _ v⟩
  map_id j := ConcreteCategory.hom_ext _ _ fun f => Subtype.ext (by
    change (SSet.stdSimplex.map (𝟙 j).unop ▷ _) ≫ f.1 = f.1
    rw [show SSet.stdSimplex.map (𝟙 j).unop = 𝟙 _ from CategoryTheory.Functor.map_id _ _,
      id_whiskerRight, Category.id_comp])
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun f => Subtype.ext (by
    change (SSet.stdSimplex.map (θ ≫ θ').unop ▷ _) ≫ f.1 =
      (SSet.stdSimplex.map θ'.unop ▷ _) ≫ (SSet.stdSimplex.map θ.unop ▷ _) ≫ f.1
    rw [show SSet.stdSimplex.map (θ ≫ θ').unop =
        SSet.stdSimplex.map θ'.unop ≫ SSet.stdSimplex.map θ.unop from
          CategoryTheory.Functor.map_comp _ _ _, comp_whiskerRight, Category.assoc])

def equivariantSphereMapBase {G : Type} [Monoid G] (L : Under (𝟙_ (Action SSet.{u} G)))
    (k : ℕ) (ι : Equiv.Perm (Fin k) →* G) : 𝟙_ SSet.{u} ⟶ equivariantSphereMap L k ι where
  app _ := TypeCat.ofHom fun _ => ⟨toUnit _ ≫ L.hom.hom, fun _ _ _ _ => rfl, fun π i _ _ =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((L.hom.comm (ι π)).symm.trans (Category.id_comp _)) i) PUnit.unit).symm⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl

def equivariantSphereMapZeroIso {G : Type} [Monoid G] (L : Under (𝟙_ (Action SSet.{u} G)))
    (ι : Equiv.Perm (Fin 0) →* G) : equivariantSphereMap L 0 ι ≅ L.right.V where
  hom :=
    { app j := TypeCat.ofHom fun f => f.1.app j (SSet.yonedaEquiv (𝟙 _), fun c => c.elim0)
      naturality j j' θ := ConcreteCategory.hom_ext _ _ fun f => by
        change f.1.app j' ((SSet.stdSimplex.map θ.unop).app j' (SSet.yonedaEquiv (𝟙 _)),
          fun c => c.elim0) = L.right.V.map θ (f.1.app j (SSet.yonedaEquiv (𝟙 _), fun c => c.elim0))
        have h := NatTrans.naturality_apply f.1 θ
          ((SSet.yonedaEquiv (𝟙 _), fun c => c.elim0) :
            (SSet.stdSimplex.obj j.unop ⊗ sphereCube.{u} 0).obj j)
        refine Eq.trans ?_ h
        refine congrArg (f.1.app j') (Prod.ext ?_ (funext fun c => c.elim0))
        exact (SSet.yonedaEquiv_naturality θ.unop (𝟙 _)).symm }
  inv :=
    { app j := TypeCat.ofHom fun x => ⟨fst _ _ ≫ SSet.yonedaEquiv.symm x,
        fun _ _ _ hv => absurd (fun c => c.elim0) hv, fun π i y v => by
          rw [Subsingleton.elim π 1, map_one, map_one]
          rfl⟩
      naturality j j' θ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (by
        change fst _ _ ≫ SSet.yonedaEquiv.symm (L.right.V.map θ x) =
          (SSet.stdSimplex.map θ.unop ▷ sphereCube.{u} 0) ≫ fst _ _ ≫ SSet.yonedaEquiv.symm x
        rw [whiskerRight_fst_assoc, SSet.yonedaEquiv_symm_naturality_left]
        rfl) }
  hom_inv_id := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun f => Subtype.ext
    (NatTrans.ext (funext fun i => ConcreteCategory.hom_ext _ _ fun yv => by
      obtain ⟨y, v⟩ := yv
      change L.right.V.map (SSet.stdSimplex.objEquiv y).op
        (f.1.app j (SSet.yonedaEquiv (𝟙 _), fun c => c.elim0)) = f.1.app i (y, v)
      refine (NatTrans.naturality_apply f.1 _ _).symm.trans
        (congrArg (f.1.app i) (Prod.ext ?_ (funext fun c => c.elim0)))
      refine (SSet.yonedaEquiv_naturality (SSet.stdSimplex.objEquiv y) (𝟙 _)).trans ?_
      exact (SSet.yonedaEquiv_map _).trans
        (SSet.stdSimplex.objEquiv.symm_apply_apply y))))
  inv_hom_id := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun x =>
    (congrArg SSet.yonedaEquiv (Category.id_comp (SSet.yonedaEquiv.symm x))).trans
      (SSet.yonedaEquiv.apply_symm_apply x))

def sphereCubeCons {k k₁ : ℕ} (hk : k + 1 = k₁) : Δ[1] ⊗ sphereCube.{u} k ⟶ sphereCube.{u} k₁ where
  app _ := TypeCat.ofHom fun tv c => Fin.cons (α := fun _ => _) tv.1 tv.2 (Fin.cast hk.symm c)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun tv => funext fun c => by
    subst hk
    refine Fin.cases ?_ (fun c => ?_) c <;> rfl

def permConsZero {k k₁ : ℕ} (hk : k + 1 = k₁) (π : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k₁) :=
  (finCongr hk).permCongr (Equiv.Perm.decomposeFin.symm (0, π))

def equivariantSphereMapσ {G : Type} [Monoid G] (L : Under (𝟙_ (Action SSet.{u} G))) (k : ℕ)
    {k₁ : ℕ} (hk : k + 1 = k₁) (ι : Equiv.Perm (Fin k) →* G) (ι' : Equiv.Perm (Fin k₁) →* G)
    (hι : ∀ π, ι' (permConsZero hk π) = ι π) :
    equivariantSphereMap L k₁ ι' ⊗ Δ[1] ⟶ equivariantSphereMap L k ι where
  app j := TypeCat.ofHom fun ft =>
    ⟨lift (fst _ _) (lift (fst _ _ ≫ SSet.yonedaEquiv.symm ft.2) (snd _ _) ≫
        sphereCubeCons hk) ≫ ft.1.1,
      fun i y v hv => ft.1.2.1 i y _ fun h => hv fun c => h (Fin.cast hk c.succ),
      fun π i y v => by
        subst hk
        have e : (fun c => Fin.cons (α := fun _ => (Δ[1] : SSet.{u}).obj i)
            ((SSet.yonedaEquiv.symm ft.2).app i y) (fun c => v (π.symm c)) (Fin.cast rfl c)) =
            fun c => Fin.cons (α := fun _ => (Δ[1] : SSet.{u}).obj i)
              ((SSet.yonedaEquiv.symm ft.2).app i y) v (Fin.cast rfl ((permConsZero rfl π).symm c))
            := by
          funext c
          refine Fin.cases ?_ (fun c => ?_) c
          · rw [show (permConsZero rfl π).symm 0 = 0 from (Equiv.symm_apply_eq _).2
              (Equiv.Perm.decomposeFin_symm_apply_zero 0 π).symm]
            rfl
          · rw [show (permConsZero rfl π).symm c.succ = (π.symm c).succ from
              (Equiv.symm_apply_eq _).2 (by
                simp only [permConsZero, Equiv.permCongr_apply, finCongr_symm, finCongr_apply,
                  Fin.cast_eq_self, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self,
                  Equiv.refl_apply, Equiv.apply_symm_apply])]
            rfl
        change ft.1.1.app i (y, fun c => Fin.cons (α := fun _ => (Δ[1] : SSet.{u}).obj i)
            ((SSet.yonedaEquiv.symm ft.2).app i y) (fun c => v (π.symm c)) (Fin.cast rfl c)) =
          (L.right.ρ (ι π)).app i (ft.1.1.app i (y, fun c =>
            Fin.cons (α := fun _ => (Δ[1] : SSet.{u}).obj i)
              ((SSet.yonedaEquiv.symm ft.2).app i y) v (Fin.cast rfl c)))
        rw [e]
        exact (ft.1.2.2 (permConsZero rfl π) i y _).trans (by rw [hι]; rfl)⟩
  naturality j j' θ := ConcreteCategory.hom_ext _ _ fun ft => Subtype.ext (NatTrans.ext
    (funext fun i => ConcreteCategory.hom_ext _ _ fun yv => by
      obtain ⟨y, v⟩ := yv
      change ft.1.1.app i (_, fun c =>
          Fin.cons (α := fun _ => (Δ[1] : SSet.{u}).obj i) _ v (Fin.cast hk.symm c)) =
        ft.1.1.app i (_, fun c =>
          Fin.cons (α := fun _ => (Δ[1] : SSet.{u}).obj i) _ v (Fin.cast hk.symm c))
      refine congrArg (fun t => ft.1.1.app i (_, fun c =>
        Fin.cons (α := fun _ => _) t v (Fin.cast hk.symm c))) ?_
      exact congrArg (fun g : _ ⟶ Δ[1] => g.app i y)
        (SSet.yonedaEquiv_symm_naturality_left θ.unop ft.2).symm))

theorem equivariantSphereMapσ_base {G : Type} [Monoid G] (L : Under (𝟙_ (Action SSet.{u} G)))
    (k : ℕ) {k₁ : ℕ} (hk : k + 1 = k₁) (ι : Equiv.Perm (Fin k) →* G)
    (ι' : Equiv.Perm (Fin k₁) →* G) (hι : ∀ π, ι' (permConsZero hk π) = ι π) :
    (equivariantSphereMapBase L k₁ ι' ▷ Δ[1]) ≫ equivariantSphereMapσ L k hk ι ι' hι =
      toUnit _ ≫ equivariantSphereMapBase L k ι :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext
    (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)))

theorem equivariantSphereMapσ_boundary {G : Type} [Monoid G]
    (L : Under (𝟙_ (Action SSet.{u} G))) (k : ℕ) {k₁ : ℕ} (hk : k + 1 = k₁)
    (ι : Equiv.Perm (Fin k) →* G) (ι' : Equiv.Perm (Fin k₁) →* G)
    (hι : ∀ π, ι' (permConsZero hk π) = ι π) :
    (equivariantSphereMap L k₁ ι' ◁ (∂Δ[1]).ι) ≫ equivariantSphereMapσ L k hk ι ι' hι =
      toUnit _ ≫ equivariantSphereMapBase L k ι :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun ft => Subtype.ext
    (NatTrans.ext (funext fun i => ConcreteCategory.hom_ext _ _ fun yv => by
      obtain ⟨f, t⟩ := ft
      obtain ⟨y, v⟩ := yv
      obtain ⟨α, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective y
      exact f.2.1 i _ _ fun h => h (Fin.cast hk 0) ((∂Δ[1]).map α.op t.2))))

def equivariantSphereMapPost {G : Type} [Monoid G] (L : Under (𝟙_ (Action SSet.{u} G))) (k : ℕ)
    (ι : Equiv.Perm (Fin k) →* G) (g : G) (hg : ∀ π, Commute g (ι π)) :
    equivariantSphereMap L k ι ⟶ equivariantSphereMap L k ι where
  app _ := TypeCat.ofHom fun f => ⟨f.1 ≫ L.right.ρ g,
    fun i y v hv => by
      change (L.right.ρ g).app i (f.1.app i (y, v)) = _
      rw [f.2.1 i y v hv]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        ((L.hom.comm g).symm.trans (Category.id_comp _)) i) PUnit.unit,
    fun π i y v => by
      change (L.right.ρ g).app i (f.1.app i (y, fun c => v (π.symm c))) =
        (L.right.ρ (ι π)).app i ((L.right.ρ g).app i (f.1.app i (y, v)))
      rw [f.2.2 π i y v]
      have e := congrArg (fun g' => (L.right.ρ g').app i (f.1.app i (y, v))) (hg π).eq
      simp only [map_mul] at e
      exact e⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (Category.assoc _ _ _)

theorem equivariantSphereMapPost_comp {G : Type} [Monoid G] (L : Under (𝟙_ (Action SSet.{u} G)))
    (k : ℕ) (ι : Equiv.Perm (Fin k) →* G) (g g' : G) (hg : ∀ π, Commute g (ι π))
    (hg' : ∀ π, Commute g' (ι π)) :
    equivariantSphereMapPost L k ι g hg ≫ equivariantSphereMapPost L k ι g' hg' =
      equivariantSphereMapPost L k ι (g' * g) fun π => (hg' π).mul_left (hg π) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun f => Subtype.ext (by
    change (f.1 ≫ L.right.ρ g) ≫ L.right.ρ g' = f.1 ≫ L.right.ρ (g' * g)
    rw [map_mul, End.mul_def, Category.assoc]))

theorem equivariantSphereMapPost_one {G : Type} [Monoid G] (L : Under (𝟙_ (Action SSet.{u} G)))
    (k : ℕ) (ι : Equiv.Perm (Fin k) →* G) :
    equivariantSphereMapPost L k ι 1 (fun _ => Commute.one_left _) = 𝟙 _ :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun f => Subtype.ext (by
    change f.1 ≫ L.right.ρ 1 = f.1
    rw [map_one, End.one_def, Category.comp_id]))

def tailPerm {m n : ℕ} (h : n ≤ m) : Equiv.Perm (Fin (m - n)) →* Equiv.Perm (Fin m) :=
  (finCongr (Nat.add_sub_cancel' h)).permCongrHom.toMonoidHom.comp
    ((Equiv.Perm.blockSum n (m - n)).comp (MonoidHom.inr _ _))

def headPerm {m n : ℕ} (h : n ≤ m) : Equiv.Perm (Fin n) →* Equiv.Perm (Fin m) :=
  (finCongr (Nat.add_sub_cancel' h)).permCongrHom.toMonoidHom.comp
    ((Equiv.Perm.blockSum n (m - n)).comp (MonoidHom.inl _ _))

theorem headPerm_commute_tailPerm {m n : ℕ} (h : n ≤ m) (γ : Equiv.Perm (Fin n))
    (π : Equiv.Perm (Fin (m - n))) : Commute (headPerm h γ) (tailPerm h π) :=
  (MonoidHom.commute_inl_inr γ π).map
    ((finCongr (Nat.add_sub_cancel' h)).permCongrHom.toMonoidHom.comp
      (Equiv.Perm.blockSum n (m - n)))

theorem blockSum_one_castAdd {n k : ℕ} (π : Equiv.Perm (Fin k)) (a : Fin n) :
    Equiv.Perm.blockSum n k (1, π) (Fin.castAdd k a) = Fin.castAdd k a := by
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left, Equiv.Perm.coe_one, id_eq]

theorem blockSum_one_natAdd {n k : ℕ} (π : Equiv.Perm (Fin k)) (d : Fin k) :
    Equiv.Perm.blockSum n k (1, π) (Fin.natAdd n d) = Fin.natAdd n (π d) := by
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]

theorem tailPerm_apply_val {m n : ℕ} (h : n ≤ m) (π : Equiv.Perm (Fin (m - n))) (c : Fin m) :
    (tailPerm h π c : ℕ) =
      if hc : (c : ℕ) < n then (c : ℕ) else n + (π ⟨c - n, by have := c.2; omega⟩ : ℕ) := by
  have e : tailPerm h π c = Fin.cast (Nat.add_sub_cancel' h)
      (Equiv.Perm.blockSum n (m - n) (1, π) (Fin.cast (Nat.add_sub_cancel' h).symm c)) := rfl
  rw [e]
  split_ifs with hc
  · rw [show Fin.cast (Nat.add_sub_cancel' h).symm c = Fin.castAdd (m - n) ⟨c, hc⟩ from
      Fin.ext rfl, blockSum_one_castAdd]
    rfl
  · rw [show Fin.cast (Nat.add_sub_cancel' h).symm c =
      Fin.natAdd n ⟨c - n, by have := c.2; omega⟩ from Fin.ext (by simp; omega),
      blockSum_one_natAdd]
    rfl

theorem tailPerm_permConsZero {m n : ℕ} (h : n + 1 ≤ m) (π : Equiv.Perm (Fin (m - (n + 1)))) :
    tailPerm (Nat.le_of_succ_le h) (permConsZero (by omega) π) = tailPerm h π := by
  refine Equiv.ext fun c => Fin.ext ?_
  rw [tailPerm_apply_val, tailPerm_apply_val]
  split_ifs with h1 h2 h2
  · rfl
  · omega
  · have hcn : (c : ℕ) = n := by omega
    have e0 : (⟨c - n, by omega⟩ : Fin (m - n)) =
        Fin.cast (show m - (n + 1) + 1 = m - n by omega) 0 := Fin.ext (by simp; omega)
    rw [e0]
    simp only [permConsZero, Equiv.permCongr_apply, finCongr_symm, finCongr_apply,
      Fin.cast_cast, Fin.cast_eq_self, Equiv.Perm.decomposeFin_symm_apply_zero, Fin.val_cast,
      Fin.val_zero]
    omega
  · have e1 : (⟨c - n, by omega⟩ : Fin (m - n)) =
        Fin.cast (show m - (n + 1) + 1 = m - n by omega)
          (Fin.succ ⟨c - (n + 1), by omega⟩) := Fin.ext (by simp; omega)
    rw [e1]
    simp only [permConsZero, Equiv.permCongr_apply, finCongr_symm, finCongr_apply,
      Fin.cast_cast, Fin.cast_eq_self, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self,
      Equiv.refl_apply, Fin.val_cast, Fin.val_succ]
    omega

abbrev coSemifreeLevel (m : ℕ) (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m))))) (n : ℕ) :
    SSet.{u} :=
  piLevel (PLift (n ≤ m)) fun h => equivariantSphereMap L (m - n) (tailPerm h.down)

def coSemifreeBase (m : ℕ) (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m))))) (n : ℕ) :
    𝟙_ SSet.{u} ⟶ coSemifreeLevel m L n where
  app j := TypeCat.ofHom fun z h => (equivariantSphereMapBase L (m - n) (tailPerm h.down)).app j z
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun z => funext fun h =>
    NatTrans.naturality_apply (equivariantSphereMapBase L (m - n) (tailPerm h.down)) θ z

def coSemifreeActHom (m : ℕ) (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m))))) (n : ℕ)
    (γ : Equiv.Perm (Fin n)) : coSemifreeLevel m L n ⟶ coSemifreeLevel m L n :=
  piLevelMap fun h => equivariantSphereMapPost L (m - n) (tailPerm h.down) (headPerm h.down γ)
    (headPerm_commute_tailPerm h.down γ)

theorem coSemifreeActHom_mul (m : ℕ) (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m)))))
    (n : ℕ) (γ δ : Equiv.Perm (Fin n)) :
    coSemifreeActHom m L n (γ * δ) = coSemifreeActHom m L n δ ≫ coSemifreeActHom m L n γ ∧
      coSemifreeActHom m L n 1 = 𝟙 _ := by
  refine ⟨NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun y => funext fun h => ?_),
    NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun y => funext fun h => ?_)⟩
  · refine Subtype.ext ?_
    change (y h).1 ≫ L.right.ρ (headPerm h.down (γ * δ)) =
      ((y h).1 ≫ L.right.ρ (headPerm h.down δ)) ≫ L.right.ρ (headPerm h.down γ)
    rw [map_mul, map_mul, End.mul_def, Category.assoc]
  · refine Subtype.ext ?_
    change (y h).1 ≫ L.right.ρ (headPerm h.down 1) = (y h).1
    rw [map_one, map_one, End.one_def, Category.comp_id]

def coSemifreeAct (m : ℕ) (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m))))) (n : ℕ) :
    Equiv.Perm (Fin n) →* Aut (coSemifreeLevel m L n) where
  toFun γ :=
    { hom := coSemifreeActHom m L n γ
      inv := coSemifreeActHom m L n γ⁻¹
      hom_inv_id := by
        rw [← (coSemifreeActHom_mul m L n γ⁻¹ γ).1, inv_mul_cancel,
          (coSemifreeActHom_mul m L n 1 1).2]
      inv_hom_id := by
        rw [← (coSemifreeActHom_mul m L n γ γ⁻¹).1, mul_inv_cancel,
          (coSemifreeActHom_mul m L n 1 1).2] }
  map_one' := Iso.ext (coSemifreeActHom_mul m L n 1 1).2
  map_mul' γ δ := Iso.ext (coSemifreeActHom_mul m L n γ δ).1

def coSemifreeσComp (m : ℕ) (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m))))) (n : ℕ)
    (h : n + 1 ≤ m) :
    equivariantSphereMap L (m - n) (tailPerm (Nat.le_of_succ_le h)) ⊗ Δ[1] ⟶
      equivariantSphereMap L (m - (n + 1)) (tailPerm h) :=
  equivariantSphereMapσ L (m - (n + 1)) (by omega) (tailPerm h)
    (tailPerm (Nat.le_of_succ_le h)) (tailPerm_permConsZero h)

def coSemifreeσ (m : ℕ) (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m))))) (n : ℕ) :
    coSemifreeLevel m L n ⊗ Δ[1] ⟶ coSemifreeLevel m L (n + 1) :=
  ({ app _ := TypeCat.ofHom fun yt h => (⟨yt.1 ⟨Nat.le_of_succ_le h.down⟩, yt.2⟩ :
        (equivariantSphereMap L (m - n) (tailPerm (Nat.le_of_succ_le h.down)) ⊗ Δ[1]).obj _)
     naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl } :
      coSemifreeLevel m L n ⊗ Δ[1] ⟶ piLevel (PLift (n + 1 ≤ m)) fun h =>
        equivariantSphereMap L (m - n) (tailPerm (Nat.le_of_succ_le h.down)) ⊗ Δ[1]) ≫
    piLevelMap fun h => coSemifreeσComp m L n h.down

theorem coSemifreeσ_base (m : ℕ) (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m)))))
    (n : ℕ) : (coSemifreeBase m L n ▷ Δ[1]) ≫ coSemifreeσ m L n =
      toUnit _ ≫ coSemifreeBase m L (n + 1) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => funext fun _ =>
    Subtype.ext (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)))

theorem coSemifreeσ_boundary (m : ℕ) (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m)))))
    (n : ℕ) : (coSemifreeLevel m L n ◁ (∂Δ[1]).ι) ≫ coSemifreeσ m L n =
      toUnit _ ≫ coSemifreeBase m L (n + 1) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun ft => funext fun h =>
    Subtype.ext (NatTrans.ext (funext fun i => ConcreteCategory.hom_ext _ _ fun yv => by
      obtain ⟨f, t⟩ := ft
      obtain ⟨y, v⟩ := yv
      obtain ⟨α, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective y
      have hk : m - (n + 1) + 1 = m - n := by have := h.down; omega
      exact (f ⟨Nat.le_of_succ_le h.down⟩).2.1 i _ _ fun h' =>
        h' (Fin.cast hk 0) ((∂Δ[1]).map α.op t.2))))

theorem blockSum_castAdd_apply {n k : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin k))
    (a : Fin n) : Equiv.Perm.blockSum n k (γ, τ) (Fin.castAdd k a) = Fin.castAdd k (γ a) := by
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]

theorem blockSum_natAdd_apply {n k : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin k))
    (d : Fin k) : Equiv.Perm.blockSum n k (γ, τ) (Fin.natAdd n d) = Fin.natAdd n (τ d) := by
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]

theorem blockSum_apply_val {n k : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin k))
    (c : Fin (n + k)) : (Equiv.Perm.blockSum n k (γ, τ) c : ℕ) =
      if hc : (c : ℕ) < n then (γ ⟨c, hc⟩ : ℕ) else n + (τ ⟨c - n, by omega⟩ : ℕ) := by
  split_ifs with hc
  · have e : Fin.castAdd k ⟨c, hc⟩ = c := Fin.ext rfl
    have := blockSum_castAdd_apply γ τ ⟨c, hc⟩
    rw [e] at this
    rw [this]
    rfl
  · have e : Fin.natAdd n ⟨c - n, by omega⟩ = c := Fin.ext (by simp; omega)
    have := blockSum_natAdd_apply γ τ ⟨c - n, by omega⟩
    rw [e] at this
    rw [this]
    simp

theorem headPerm_apply_val {m n : ℕ} (h : n ≤ m) (γ : Equiv.Perm (Fin n)) (c : Fin m) :
    (headPerm h γ c : ℕ) = if hc : (c : ℕ) < n then (γ ⟨c, hc⟩ : ℕ) else (c : ℕ) := by
  have e : headPerm h γ c = Fin.cast (Nat.add_sub_cancel' h)
      (Equiv.Perm.blockSum n (m - n) (γ, 1) (Fin.cast (Nat.add_sub_cancel' h).symm c)) := rfl
  rw [e, Fin.val_cast, blockSum_apply_val]
  simp only [Fin.val_cast, Equiv.Perm.coe_one, id_eq]
  split_ifs with hc
  · rfl
  · omega

theorem headPerm_mul_tailPerm {m n p : ℕ} (h : n + p ≤ m) (γ : Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin p)) :
    headPerm (Nat.le_of_add_right_le h) γ *
        tailPerm (Nat.le_of_add_right_le h) (headPerm (show p ≤ m - n by omega) τ) =
      headPerm h (Equiv.Perm.blockSum n p (γ, τ)) := by
  refine Equiv.ext fun c => Fin.ext ?_
  rw [Equiv.Perm.mul_apply]
  have ht := tailPerm_apply_val (Nat.le_of_add_right_le h)
    (headPerm (show p ≤ m - n by omega) τ) c
  rcases lt_or_ge (c : ℕ) n with hc | hc
  · rw [dif_pos hc] at ht
    have hx : tailPerm (Nat.le_of_add_right_le h) (headPerm (show p ≤ m - n by omega) τ) c = c :=
      Fin.ext ht
    rw [hx, headPerm_apply_val, headPerm_apply_val, dif_pos hc, dif_pos (by omega),
      blockSum_apply_val, dif_pos hc]
  · rw [dif_neg (by omega), headPerm_apply_val] at ht
    rw [headPerm_apply_val, dif_neg (by rw [ht]; omega), ht, headPerm_apply_val]
    rcases lt_or_ge (c : ℕ) (n + p) with hc' | hc'
    · rw [dif_pos (show ((⟨c - n, by omega⟩ : Fin (m - n)) : ℕ) < p by simp; omega),
        dif_pos hc', blockSum_apply_val,
        dif_neg (show ¬((⟨c, hc'⟩ : Fin (n + p)) : ℕ) < n by simp; omega)]
    · rw [dif_neg (show ¬((⟨c - n, by omega⟩ : Fin (m - n)) : ℕ) < p by simp; omega),
        dif_neg (by omega)]
      simp
      omega

theorem coSemifree_iter_apply (m : ℕ) (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m)))))
    (n : ℕ) (j : SimplexCategoryᵒᵖ) : ∀ (p : ℕ) (y : (coSemifreeLevel m L n).obj j)
    (v : Fin p → (Δ[1] : SSet.{u}).obj j) (h' : n + p ≤ m) (i : SimplexCategoryᵒᵖ)
    (y' : (SSet.stdSimplex.obj j.unop : SSet.{u}).obj i)
    (w : (sphereCube.{u} (m - (n + p))).obj i),
    (iterStructureMap (coSemifreeσ m L) n j p y v ⟨h'⟩).1.app i ⟨y', w⟩ =
      (y ⟨by omega⟩).1.app i ⟨y', fun c => if hc : (c : ℕ) < p then
        (SSet.yonedaEquiv.symm (v ⟨c, hc⟩)).app i y' else w ⟨c - p, by have := c.2; omega⟩⟩ := by
  intro p
  induction p with
  | zero =>
    intro y v h' i y' w
    exact congrArg (fun w' => (y ⟨by omega⟩).1.app i ⟨y', w'⟩)
      (funext fun c => by simp)
  | succ p ih =>
    intro y v h' i y' w
    have hk : m - (n + p + 1) + 1 = m - (n + p) := by omega
    change (iterStructureMap (coSemifreeσ m L) n j p y (Fin.init v) ⟨by omega⟩).1.app i
      ⟨y', fun c => Fin.cons (α := fun _ => (Δ[1] : SSet.{u}).obj i)
        ((SSet.yonedaEquiv.symm (v (Fin.last p))).app i y') w (Fin.cast hk.symm c)⟩ = _
    refine (ih y (Fin.init v) _ i y' _).trans ?_
    refine congrArg (fun w' => (y ⟨by omega⟩).1.app i ⟨y', w'⟩) (funext fun c => ?_)
    rcases lt_or_ge (c : ℕ) p with hc | hc
    · rw [dif_pos hc, dif_pos (by omega)]
      rfl
    · rw [dif_neg (by omega)]
      rcases Nat.eq_or_lt_of_le hc with hc' | hc'
      · rw [dif_pos (by omega)]
        rw [show (Fin.cast hk.symm ⟨c - p, by have := c.2; omega⟩ : Fin (m - (n + p + 1) + 1)) = 0
          from Fin.ext (by simp; omega)]
        exact congrArg (fun a => (SSet.yonedaEquiv.symm (v a)).app i y') (Fin.ext (by simp; omega))
      · rw [dif_neg (by omega)]
        rw [show (Fin.cast hk.symm ⟨c - p, by have := c.2; omega⟩ : Fin (m - (n + p + 1) + 1)) =
          Fin.succ ⟨c - (p + 1), by have := c.2; omega⟩ from Fin.ext (by simp; omega)]
        rfl

theorem coSemifree_equivariant (m : ℕ) (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m)))))
    (n p : ℕ) (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin p)) (j : SimplexCategoryᵒᵖ)
    (y : (coSemifreeLevel m L n).obj j) (v : Fin p → (Δ[1] : SSet.{u}).obj j) :
    iterStructureMap (coSemifreeσ m L) n j p ((coSemifreeAct m L n γ).hom.app j y)
        (fun i => v (τ.symm i)) =
      (coSemifreeAct m L (n + p) (Equiv.Perm.blockSum n p (γ, τ))).hom.app j
        (iterStructureMap (coSemifreeσ m L) n j p y v) := by
  funext h'
  obtain ⟨h'⟩ := h'
  refine Subtype.ext (NatTrans.ext (funext fun i => ConcreteCategory.hom_ext _ _ fun yw => ?_))
  obtain ⟨y', w⟩ := yw
  have hp : p ≤ m - n := by omega
  refine (coSemifree_iter_apply m L n j p _ _ h' i y' w).trans ?_
  refine Eq.trans ?_ (congrArg (fun x => (L.right.ρ (headPerm h'
    (Equiv.Perm.blockSum n p (γ, τ)))).app i x)
      (coSemifree_iter_apply m L n j p y v h' i y' w).symm)
  rw [← headPerm_mul_tailPerm h' γ τ, map_mul]
  refine congrArg (fun x => (L.right.ρ (headPerm (Nat.le_of_add_right_le h') γ)).app i x) ?_
  have hcomb : (fun c : Fin (m - n) => if hc : (c : ℕ) < p then
      (SSet.yonedaEquiv.symm (v (τ.symm ⟨c, hc⟩))).app i y' else w ⟨c - p, by have := c.2; omega⟩) =
      fun c => (fun c : Fin (m - n) => if hc : (c : ℕ) < p then
        (SSet.yonedaEquiv.symm (v ⟨c, hc⟩)).app i y' else w ⟨c - p, by have := c.2; omega⟩)
          ((headPerm hp τ).symm c) := by
    funext c
    have hs : (headPerm hp τ).symm c = headPerm hp τ⁻¹ c := by rw [map_inv]; rfl
    have hv := headPerm_apply_val hp τ⁻¹ c
    rw [hs]
    beta_reduce
    rcases lt_or_ge (c : ℕ) p with hc | hc
    · rw [dif_pos hc] at hv
      rw [dif_pos hc, dif_pos (by rw [hv]; exact (τ⁻¹ ⟨c, hc⟩).2)]
      exact congrArg (fun a => (SSet.yonedaEquiv.symm (v a)).app i y') (Fin.ext hv.symm)
    · rw [dif_neg (by omega)] at hv
      rw [dif_neg (by omega), dif_neg (by omega)]
      exact congrArg w (Fin.ext (by simp only [hv]))
  refine (congrArg (fun w' => (y ⟨by omega⟩).1.app i ⟨y', w'⟩) hcomb).trans ?_
  exact (y ⟨by omega⟩).2.2 (headPerm hp τ) i y' (fun c : Fin (m - n) => if hc : (c : ℕ) < p then
    (SSet.yonedaEquiv.symm (v ⟨c, hc⟩)).app i y' else w ⟨c - p, by have := c.2; omega⟩)

def coSemifreeObj (m : ℕ) (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m))))) :
    SSet.SymmetricSpectrum.{u} where
  X := coSemifreeLevel m L
  base := coSemifreeBase m L
  act := coSemifreeAct m L
  act_base n γ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => funext
    fun h => Subtype.ext (by
      have e : L.hom.hom ≫ L.right.ρ (headPerm h.down γ) = L.hom.hom :=
        (L.hom.comm _).symm.trans (Category.id_comp _)
      change (toUnit _ ≫ L.hom.hom) ≫ L.right.ρ (headPerm h.down γ) = toUnit _ ≫ L.hom.hom
      rw [Category.assoc, e]))
  σ := coSemifreeσ m L
  σ_base := coSemifreeσ_base m L
  σ_boundary := coSemifreeσ_boundary m L
  equivariant n p γ τ j y v := coSemifree_equivariant m L n p γ τ j y v

def equivariantSphereMapMap {G : Type} [Monoid G] {L L' : Under (𝟙_ (Action SSet.{u} G))}
    (φ : L ⟶ L') (k : ℕ) (ι : Equiv.Perm (Fin k) →* G) :
    equivariantSphereMap L k ι ⟶ equivariantSphereMap L' k ι where
  app _ := TypeCat.ofHom fun f => ⟨f.1 ≫ φ.right.hom,
    fun i y v hv => by
      change φ.right.hom.app i (f.1.app i (y, v)) = _
      rw [f.2.1 i y v hv]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg Action.Hom.hom (Under.w φ)) i) PUnit.unit,
    fun π i y v => by
      change φ.right.hom.app i (f.1.app i (y, fun c => v (π.symm c))) =
        (L'.right.ρ (ι π)).app i (φ.right.hom.app i (f.1.app i (y, v)))
      rw [f.2.2 π i y v]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (φ.right.comm (ι π)) i) _⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (Category.assoc _ _ _)

def coSemifreeMap (m : ℕ) {L L' : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m))))}
    (φ : L ⟶ L') : coSemifreeObj m L ⟶ coSemifreeObj m L' where
  app n := piLevelMap fun h => equivariantSphereMapMap φ (m - n) (tailPerm h.down)
  base n := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => funext fun _ =>
    Subtype.ext (by
      change (toUnit _ ≫ L.hom.hom) ≫ φ.right.hom = toUnit _ ≫ L'.hom.hom
      rw [Category.assoc, ← Action.comp_hom, Under.w φ]))
  act n γ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun y => funext fun h =>
    Subtype.ext (by
      change ((y h).1 ≫ L.right.ρ (headPerm h.down γ)) ≫ φ.right.hom =
        ((y h).1 ≫ φ.right.hom) ≫ L'.right.ρ (headPerm h.down γ)
      rw [Category.assoc, Category.assoc, φ.right.comm]))
  σ n := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => funext fun _ =>
    Subtype.ext (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)))

def coSemifreeFunctor (m : ℕ) :
    Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m)))) ⥤ SSet.SymmetricSpectrum.{u} where
  obj := coSemifreeObj m
  map := coSemifreeMap m
  map_id L := SymmetricSpectrum.Hom.ext (funext fun _ => NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun y => funext fun h => Subtype.ext (by
      change (y h).1 ≫ 𝟙 _ = (y h).1
      exact Category.comp_id _)))
  map_comp φ ψ := SymmetricSpectrum.Hom.ext (funext fun _ => NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun y => funext fun h => Subtype.ext (by
      change (y h).1 ≫ φ.right.hom ≫ ψ.right.hom = ((y h).1 ≫ φ.right.hom) ≫ ψ.right.hom
      exact (Category.assoc _ _ _).symm)))

theorem iterStructureMap_naturality (X : SSet.SymmetricSpectrum.{u}) (n : ℕ)
    {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (p : ℕ) : ∀ (x : (X.X n).obj k)
    (v : Fin p → (Δ[1] : SSet.{u}).obj k),
    (X.X (n + p)).map θ (iterStructureMap X.σ n k p x v) =
      iterStructureMap X.σ n k' p ((X.X n).map θ x) (fun i => (Δ[1] : SSet.{u}).map θ (v i)) := by
  induction p with
  | zero => intro _ _; rfl
  | succ p ih =>
    intro x v
    exact (NatTrans.naturality_apply (X.σ (n + p)) θ
      ⟨iterStructureMap X.σ n k p x (Fin.init v), v (Fin.last p)⟩).symm.trans
      (congrArg (fun z => (X.σ (n + p)).app k' ⟨z, (Δ[1] : SSet.{u}).map θ (v (Fin.last p))⟩)
        (ih x (Fin.init v)))

theorem iterStructureMap_base (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (p : ℕ) : ∀ (v : Fin p → (Δ[1] : SSet.{u}).obj k),
    iterStructureMap X.σ n k p ((X.base n).app k PUnit.unit) v =
      (X.base (n + p)).app k PUnit.unit := by
  induction p with
  | zero => intro _; rfl
  | succ p ih =>
    intro v
    change (X.σ (n + p)).app k ⟨iterStructureMap X.σ n k p ((X.base n).app k PUnit.unit)
      (Fin.init v), v (Fin.last p)⟩ = _
    rw [ih (Fin.init v)]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (X.σ_base (n + p)) k)
      ⟨PUnit.unit, v (Fin.last p)⟩

theorem iterStructureMap_fatBoundary (X : SSet.SymmetricSpectrum.{u}) (n : ℕ)
    (k : SimplexCategoryᵒᵖ) (p : ℕ) : ∀ (x : (X.X n).obj k)
    (v : Fin p → (Δ[1] : SSet.{u}).obj k), (¬∀ c, CubeInterior k (v c)) →
    iterStructureMap X.σ n k p x v = (X.base (n + p)).app k PUnit.unit := by
  induction p with
  | zero => intro _ _ hv; exact absurd (fun c => c.elim0) hv
  | succ p ih =>
    intro x v hv
    change (X.σ (n + p)).app k ⟨iterStructureMap X.σ n k p x (Fin.init v), v (Fin.last p)⟩ = _
    by_cases hl : CubeInterior k (v (Fin.last p))
    · have hi : ¬∀ c, CubeInterior k (Fin.init v c) := fun h => hv fun c =>
        Fin.lastCases hl (fun c => h c) c
      rw [ih x (Fin.init v) hi]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (X.σ_base (n + p)) k)
        ⟨PUnit.unit, v (Fin.last p)⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (X.σ_boundary (n + p)) k)
        ⟨iterStructureMap X.σ n k p x (Fin.init v), ⟨v (Fin.last p), not_not.mp hl⟩⟩

end SSet.SymmetricSpectrum
