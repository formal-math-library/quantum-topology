import Canon.AlgebraicTopology.Spectrum.Symmetric.Enriched.SmashProduct
import Canon.AlgebraicTopology.Spectrum.Symmetric.Enriched.SmashProduct.Sanity
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject


universe v u

open CategoryTheory Limits MonoidalCategory Simplicial Opposite
open CategoryTheory.SimplicialCategory CategoryTheory.SimplicialCategory.SymmetricSpectrum

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Enriched.SmashProduct

noncomputable section


section Vertex

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

def toZero (j : SimplexCategoryᵒᵖ) : op (SimplexCategory.mk 0) ⟶ j :=
  (SimplexCategory.isTerminalZero.from j.unop).op

theorem toZero_unique {j : SimplexCategoryᵒᵖ} (θ : op (SimplexCategory.mk 0) ⟶ j) :
    θ = toZero j :=
  Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)

def vertexMap {K : SSet.{v}} (w : K.obj (op (SimplexCategory.mk 0))) : 𝟙_ SSet.{v} ⟶ K where
  app j := ↾fun _ => K.map (toZero j) w
  naturality j j' θ := by
    ext
    change K.map (toZero j') w = K.map θ (K.map (toZero j) w)
    rw [← Functor.map_comp_apply, toZero_unique (toZero j ≫ θ)]

def ofVertex {x y : C} (w : (x ⟶[SSet.{v}] y).obj (op (SimplexCategory.mk 0))) : x ⟶ y :=
  (eHomEquiv SSet.{v}).symm (vertexMap w)

theorem toLevel_ofVertex {x y : C} (w : (x ⟶[SSet.{v}] y).obj (op (SimplexCategory.mk 0)))
    (j : SimplexCategoryᵒᵖ) :
    (toLevel C j).map (ofVertex w) = (x ⟶[SSet.{v}] y).map (toZero j) w := by
  change (eHomEquiv SSet.{v} ((eHomEquiv SSet.{v}).symm (vertexMap w))).app j PUnit.unit = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem toLevel_map {x y : C} (g : x ⟶ y) {j j' : SimplexCategoryᵒᵖ} (θ : j ⟶ j') :
    (x ⟶[SSet.{v}] y).map θ ((toLevel C j).map g) = (toLevel C j').map g :=
  (NatTrans.naturality_apply (eHomEquiv SSet.{v} g) θ PUnit.unit).symm

theorem ofVertex_toLevel {x y : C} (g : x ⟶ y) :
    ofVertex ((toLevel C (op (SimplexCategory.mk 0))).map g) = g := by
  refine ((eHomEquiv SSet.{v}).symm_apply_eq).2 ?_
  ext j u
  exact toLevel_map g (toZero j)

theorem toLevel_zero_injective {x y : C} {f g : x ⟶ y}
    (h : (toLevel C (op (SimplexCategory.mk 0))).map f =
      (toLevel C (op (SimplexCategory.mk 0))).map g) : f = g := by
  rw [← ofVertex_toLevel f, h, ofVertex_toLevel]

end Vertex


abbrev SPt : Type 1 := SimplicialObject Pointed.{0}

instance : HasZeroMorphisms Pointed.{0} where
  zero _ Y := ⟨⟨fun _ => Y.point, rfl⟩⟩
  comp_zero _ _ := rfl
  zero_comp _ _ _ f := Pointed.Hom.ext (funext fun _ => f.map_point)

instance : HasZeroMorphisms SPt := inferInstanceAs (HasZeroMorphisms (SimplexCategoryᵒᵖ ⥤ _))

theorem level_comp_zero {X Y W : SPt} {j : SimplexCategoryᵒᵖ}
    (u : Quiver.Hom (V := EnrichedLevel SPt j) X Y) :
    u ≫ (toLevel SPt j).map (0 : Y ⟶ W) = (toLevel SPt j).map (0 : X ⟶ W) :=
  Functor.functorHom_ext fun _ _ => rfl

theorem level_zero_comp {X Y W : SPt} {j : SimplexCategoryᵒᵖ}
    (u : Quiver.Hom (V := EnrichedLevel SPt j) Y W) :
    (toLevel SPt j).map (0 : X ⟶ Y) ≫ u = (toLevel SPt j).map (0 : X ⟶ W) :=
  Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun _ => (u.app d f).map_point)


theorem normalize_of {n : ℕ} {k : SimplexCategoryᵒᵖ} (v : SSet.OpenCube.{0} n k) :
    SSet.OpenCube.normalize v.1 = Option.some v :=
  dif_pos v.2

theorem normalize_of_not {n : ℕ} {k : SimplexCategoryᵒᵖ} (v : Fin n → (Δ[1] : SSet.{0}).obj k)
    (h : ¬∀ i, SSet.CubeInterior k (v i)) : SSet.OpenCube.normalize v = none :=
  dif_neg h

theorem lift_id {n : ℕ} {k : SimplexCategoryᵒᵖ} (x : Option (SSet.OpenCube.{0} n k)) :
    SSet.OpenCube.lift id x = x := by
  cases x with
  | none => rfl
  | some v => exact normalize_of v

theorem lift_lift {n n' n'' : ℕ} {k k' k'' : SimplexCategoryᵒᵖ}
    (F : (Fin n → (Δ[1] : SSet.{0}).obj k) → Fin n' → (Δ[1] : SSet.{0}).obj k')
    (G : (Fin n' → (Δ[1] : SSet.{0}).obj k') → Fin n'' → (Δ[1] : SSet.{0}).obj k'')
    (hG : ∀ v, (∀ j, SSet.CubeInterior k'' (G v j)) → ∀ i, SSet.CubeInterior k' (v i))
    (x : Option (SSet.OpenCube.{0} n k)) :
    SSet.OpenCube.lift G (SSet.OpenCube.lift F x) = SSet.OpenCube.lift (G ∘ F) x := by
  cases x with
  | none => rfl
  | some v =>
    show (SSet.OpenCube.normalize (F v.1)).bind _ = SSet.OpenCube.normalize (G (F v.1))
    by_cases h : ∀ i, SSet.CubeInterior k' (F v.1 i)
    · rw [normalize_of ⟨F v.1, h⟩]
      rfl
    · rw [normalize_of_not _ h, normalize_of_not _ fun h' => h (hG _ h')]
      rfl

theorem interior_of_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (t : (Δ[1] : SSet.{0}).obj k)
    (h : SSet.CubeInterior k' ((Δ[1] : SSet.{0}).map θ t)) : SSet.CubeInterior k t :=
  fun ht => h ((∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).map θ ht)

theorem interior_of_perm {n : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n))
    (v : Fin n → (Δ[1] : SSet.{0}).obj k) (h : ∀ j, SSet.CubeInterior k (v (γ.symm j)))
    (i : Fin n) : SSet.CubeInterior k (v i) := by
  simpa only [Equiv.symm_apply_apply] using h (γ i)

theorem interior_of_snoc {n : ℕ} {k : SimplexCategoryᵒᵖ} (v : Fin n → (Δ[1] : SSet.{0}).obj k)
    (t : (Δ[1] : SSet.{0}).obj k)
    (h : ∀ j, SSet.CubeInterior k (Fin.snoc (α := fun _ => _) v t j))
    (i : Fin n) : SSet.CubeInterior k (v i) := by
  simpa only [Fin.snoc_castSucc] using h i.castSucc

theorem interior_of_append {n m : ℕ} {k : SimplexCategoryᵒᵖ}
    (v : Fin n → (Δ[1] : SSet.{0}).obj k) (w : Fin m → (Δ[1] : SSet.{0}).obj k)
    (h : ∀ j, SSet.CubeInterior k (Fin.append v w j)) (i : Fin n) :
    SSet.CubeInterior k (v i) := by
  simpa only [Fin.append_left] using h (Fin.castAdd m i)

theorem blockSum_symm_castAdd {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (j : Fin n) : (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.castAdd m j) =
      Fin.castAdd m (γ.symm j) := by
  rw [Equiv.symm_apply_eq]
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply, finSumFinEquiv_apply_left]

theorem blockSum_symm_natAdd {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (j : Fin m) : (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.natAdd n j) =
      Fin.natAdd n (τ.symm j) := by
  rw [Equiv.symm_apply_eq]
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.apply_symm_apply, finSumFinEquiv_apply_right]

def sph (n : ℕ) : SPt where
  obj k := ⟨(SSet.sphereLevel.{0} n).obj k, none⟩
  map θ := ⟨fun x => (SSet.sphereLevel.{0} n).map θ x, rfl⟩
  map_id k := Pointed.Hom.ext (funext fun x => by
    change (SSet.sphereLevel.{0} n).map (𝟙 k) x = x
    rw [CategoryTheory.Functor.map_id]
    rfl)
  map_comp f g := Pointed.Hom.ext (funext fun x => by
    change (SSet.sphereLevel.{0} n).map (f ≫ g) x =
      (SSet.sphereLevel.{0} n).map g ((SSet.sphereLevel.{0} n).map f x)
    rw [CategoryTheory.Functor.map_comp]
    rfl)

def sphHom {n m : ℕ} (φ : SSet.sphereLevel.{0} n ⟶ SSet.sphereLevel.{0} m)
    (hφ : ∀ k, φ.app k none = none) : sph n ⟶ sph m where
  app k := ⟨fun x => φ.app k x, hφ k⟩
  naturality k k' θ := Pointed.Hom.ext (funext fun x => by
    change φ.app k' ((SSet.sphereLevel.{0} n).map θ x) = (SSet.sphereLevel.{0} m).map θ (φ.app k x)
    exact NatTrans.naturality_apply φ θ x)

def sphAction (n : ℕ) : Equiv.Perm (Fin n) →* Aut (sph n) where
  toFun γ :=
    { hom := sphHom (SSet.sphereLevelAction.{0} n γ).hom fun _ => rfl
      inv := sphHom (SSet.sphereLevelAction.{0} n γ).inv fun _ => rfl
      hom_inv_id := NatTrans.ext (funext fun k => Pointed.Hom.ext (funext fun x =>
        ConcreteCategory.congr_hom ((SSet.sphereLevelAction.{0} n γ).hom_inv_id_app k) x))
      inv_hom_id := NatTrans.ext (funext fun k => Pointed.Hom.ext (funext fun x =>
        ConcreteCategory.congr_hom ((SSet.sphereLevelAction.{0} n γ).inv_hom_id_app k) x)) }
  map_one' := Iso.ext (NatTrans.ext (funext fun k => Pointed.Hom.ext (funext fun x => by
    change (SSet.sphereLevelAction.{0} n 1).hom.app k x = x
    rw [map_one]
    rfl)))
  map_mul' γ δ := Iso.ext (NatTrans.ext (funext fun k => Pointed.Hom.ext (funext fun x => by
    change (SSet.sphereLevelAction.{0} n (γ * δ)).hom.app k x =
      (SSet.sphereLevelAction.{0} n γ).hom.app k ((SSet.sphereLevelAction.{0} n δ).hom.app k x)
    rw [map_mul]
    rfl)))

def sphσ (n : ℕ) : (Δ[1] : SSet.{0}) ⟶ (sph n ⟶[SSet.{0}] sph (n + 1)) :=
  (Functor.functorHomEquiv (sph n) (sph (n + 1)) Δ[1]).symm
    { app := fun d t => ⟨fun x => SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v t) x,
        rfl⟩
      naturality := fun {d e} g t => Pointed.Hom.ext (funext fun x => by
        change SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v
            ((Δ[1] : SSet.{0}).map g t))
            (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map g (v i)) x) =
          SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map g (v i))
            (SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v t) x)
        have e1 := lift_lift (fun v i => (Δ[1] : SSet.{0}).map g (v i))
          (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map g t))
          (interior_of_snoc (t := (Δ[1] : SSet.{0}).map g t)) x
        have e2 := lift_lift (fun v => Fin.snoc (α := fun _ => _) v t)
          (fun v i => (Δ[1] : SSet.{0}).map g (v i)) (fun v h i => interior_of_map g _ (h i)) x
        exact e1.trans (Eq.trans (congrArg (SSet.OpenCube.lift · x) (funext fun v =>
          (Fin.comp_snoc _ v t).symm)) e2.symm)) }

theorem iter_sphσ (n : ℕ) (k : SimplexCategoryᵒᵖ) : ∀ m (w : Fin m → (Δ[1] : SSet.{0}).obj k)
    (d : SimplexCategoryᵒᵖ) (f : k ⟶ d) (x : (sph n).obj d),
    ((iterStructureMap sphσ n k m w : (sph n ⟶[SSet.{0}] sph (n + m)).obj k).app d f).toFun x =
      SSet.OpenCube.lift (fun v => Fin.append v fun i => (Δ[1] : SSet.{0}).map f (w i)) x := by
  intro m
  induction m with
  | zero =>
    intro w d f x
    exact ((congrArg (SSet.OpenCube.lift · x)
      (funext fun v => funext fun i => Fin.append_left v _ i)).trans (lift_id x)).symm
  | succ m ih =>
    intro w d f x
    change SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v
      ((Δ[1] : SSet.{0}).map f (w (Fin.last m))))
        (((iterStructureMap sphσ n k m (Fin.init w) : (sph n ⟶[SSet.{0}] sph (n + m)).obj k).app
          d f).toFun x) = _
    rw [ih]
    have e2 := lift_lift
      (fun v => Fin.append v fun i => (Δ[1] : SSet.{0}).map f (Fin.init w i))
      (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map f (w (Fin.last m))))
      (interior_of_snoc (t := (Δ[1] : SSet.{0}).map f (w (Fin.last m)))) x
    exact e2.trans (congrArg (SSet.OpenCube.lift · x) (funext fun v =>
      (Fin.append_snoc v _ _).symm.trans
        (congrArg (Fin.append v) (Fin.snoc_init_self (α := fun _ => _)
          fun i => (Δ[1] : SSet.{0}).map f (w i)))))

def sphereSpectrumSPt : SymmetricSpectrum SPt where
  X := sph
  act := sphAction
  σ := sphσ
  σ_boundary n := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨t, ht⟩ => ?_)
    apply Functor.functorHom_ext
    intro d f
    refine Pointed.Hom.ext (funext fun x => ?_)
    cases x with
    | none => rfl
    | some v =>
      refine normalize_of_not _ fun h => ?_
      have h' := h (Fin.last n)
      simp only [Fin.snoc_last] at h'
      exact h' ((∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).map f ht)
  equivariant n m γ τ k w := by
    apply Functor.functorHom_ext
    intro d f
    refine Pointed.Hom.ext (funext fun x => ?_)
    refine (iter_sphσ n k m (fun i => w (τ.symm i)) d f
      (SSet.OpenCube.lift (fun v i => v (γ.symm i)) x)).trans (Eq.trans ?_ (congrArg
        (SSet.OpenCube.lift fun v i => v ((Equiv.Perm.blockSum n m (γ, τ)).symm i))
        (iter_sphσ n k m w d f x)).symm)
    have e1 := lift_lift (fun v i => v (γ.symm i))
      (fun v => Fin.append v fun j => (Δ[1] : SSet.{0}).map f (w (τ.symm j)))
      (interior_of_append (w := fun j => (Δ[1] : SSet.{0}).map f (w (τ.symm j)))) x
    have e2 := lift_lift (fun v => Fin.append v fun j => (Δ[1] : SSet.{0}).map f (w j))
      (fun v i => v ((Equiv.Perm.blockSum n m (γ, τ)).symm i))
      (interior_of_perm (Equiv.Perm.blockSum n m (γ, τ))) x
    refine e1.trans (Eq.trans (congrArg (SSet.OpenCube.lift · x)
      (funext fun v => funext fun i => ?_)) e2.symm)
    let w' : Fin m → (Δ[1] : SSet.{0}).obj d := fun j => (Δ[1] : SSet.{0}).map f (w j)
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · exact (Fin.append_left _ _ a).trans ((congrArg (Fin.append v w')
        (blockSum_symm_castAdd γ τ a)).trans (Fin.append_left v w' _)).symm
    · exact (Fin.append_right _ _ b).trans ((congrArg (Fin.append v w')
        (blockSum_symm_natAdd γ τ b)).trans (Fin.append_right v w' _)).symm


def cube0 (k : SimplexCategoryᵒᵖ) : SSet.OpenCube.{0} 0 k := ⟨fun i => i.elim0, fun i => i.elim0⟩

theorem cube0_eq {k : SimplexCategoryᵒᵖ} (c : SSet.OpenCube.{0} 0 k) : c = cube0 k :=
  Subtype.ext (funext fun i => i.elim0)

theorem sphere0_map_some {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (c : SSet.OpenCube.{0} 0 k) :
    (SSet.sphereLevel.{0} 0).map θ (some c) = some (cube0 k') := by
  change SSet.OpenCube.normalize (fun i => (Δ[1] : SSet.{0}).map θ (c.1 i)) = _
  exact (normalize_of ⟨_, fun i => i.elim0⟩).trans (congrArg some (cube0_eq _))

abbrev sphere0 : PointedSSet.{0} := Under.mk (SSet.SymmetricSpectrum.sphereSpectrum.{0}.base 0)

abbrev S0 : Action PointedSSet.{0} (Equiv.Perm (Fin 0)) := Action.trivial _ sphere0

abbrev someS {j : SimplexCategoryᵒᵖ} (c : SSet.OpenCube.{0} 0 j) : (Under.right S0.V).obj j :=
  (some c : Option (SSet.OpenCube.{0} 0 j))

def pick {x y : SPt} (g₀ g₁ : x ⟶ y) : SSet.sphereLevel.{0} 0 ⟶ (x ⟶[SSet.{0}] y) where
  app j := ↾fun l => match l with
    | none => (toLevel SPt j).map g₀
    | some _ => (toLevel SPt j).map g₁
  naturality j j' θ := by
    ext l
    cases l with
    | none => exact (toLevel_map g₀ θ).symm
    | some c =>
      change (match (SSet.sphereLevel.{0} 0).map θ (some c) with
        | none => (toLevel SPt j').map g₀
        | some _ => (toLevel SPt j').map g₁) = _
      rw [sphere0_map_some]
      exact (toLevel_map g₁ θ).symm

theorem blockSum_zero_right {n : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin 0)) :
    (finCongr (rfl : n + 0 = n)).permCongr (Equiv.Perm.blockSum n 0 (γ, τ)) = γ := by
  refine Equiv.ext fun i => ?_
  have h := blockSum_symm_castAdd γ⁻¹ τ⁻¹ i
  rw [Equiv.Perm.inv_def, Equiv.Perm.inv_def, Equiv.symm_symm] at h
  rw [show (Equiv.Perm.blockSum n 0 (γ.symm, τ.symm)) = (Equiv.Perm.blockSum n 0 (γ, τ))⁻¹ by
    rw [← map_inv]; rfl, Equiv.Perm.inv_def, Equiv.symm_symm] at h
  exact h

theorem blockSum_one_shuffle (n : ℕ) :
    Equiv.Perm.blockSum n (0 + 1) (1, Equiv.Perm.blockShuffleTo 1 0 (0 + 1) (Nat.add_comm 1 0)) =
      1 := by
  have h1 : ∀ e : Equiv.Perm (Fin (0 + 1)), e = 1 := fun e => Equiv.ext fun i => Fin.ext (by
    have h2 := (e i).isLt
    have h3 := ((1 : Equiv.Perm (Fin (0 + 1))) i).isLt
    omega)
  rw [h1 (Equiv.Perm.blockShuffleTo 1 0 (0 + 1) (Nat.add_comm 1 0)), Prod.mk_one_one, map_one]

theorem toLevel_act_one {X : SymmetricSpectrum SPt} (n : ℕ) (j : SimplexCategoryᵒᵖ) :
    (toLevel SPt j).map (X.act n 1).hom = 𝟙 _ := by
  rw [map_one]
  exact (toLevel SPt j).map_id _

theorem hom_ext_of_app {A B : SymmetricSpectrum SPt} {F G : A ⟶ B}
    (h : ∀ n, Hom.app F n = Hom.app G n) : F = G := by
  obtain ⟨a, _, _⟩ := F
  obtain ⟨b, _, _⟩ := G
  obtain rfl : a = b := funext h
  rfl

section RightTwisted

variable (X : SymmetricSpectrum SPt)

def rightUnitPairing : RightTwistedPairing 0 X S0 X where
  f n k h := pick 0 (eqToHom (congrArg X.X h))
  base n k h := by
    ext j u
    rfl
  equivariant n k h γ τ j l := by
    subst h
    change (toLevel SPt j).map (X.act n γ).hom ≫ (pick 0 (𝟙 _)).app j l =
      (pick 0 (𝟙 _)).app j l ≫ (toLevel SPt j).map (X.act n _).hom
    rw [blockSum_zero_right]
    cases l with
    | none => exact (level_comp_zero _).trans (level_zero_comp _).symm
    | some c =>
      exact Functor.functorHom_ext fun d f => rfl
  σ n j l t := by
    rw [blockSum_one_shuffle, toLevel_act_one]
    cases l with
    | none =>
      exact (level_zero_comp _).trans
        (Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => rfl))
    | some c => exact Functor.functorHom_ext fun d f => rfl

variable {X}

abbrev rVertex {Z : SymmetricSpectrum SPt} (β : RightTwistedPairing 0 X S0 Z) (n : ℕ) :
    (X.X n ⟶[SSet.{0}] Z.X n).obj (op (SimplexCategory.mk 0)) :=
  (β.f n n rfl).app (op (SimplexCategory.mk 0)) (someS (cube0 _))

theorem rKey {Z : SymmetricSpectrum SPt} (β : RightTwistedPairing 0 X S0 Z) (n : ℕ)
    (j : SimplexCategoryᵒᵖ) (c : SSet.OpenCube.{0} 0 j) :
    (toLevel SPt j).map (ofVertex (rVertex β n)) = (β.f n n rfl).app j (someS c) := by
  rw [toLevel_ofVertex]
  exact (NatTrans.naturality_apply (β.f n n rfl) (toZero j) (someS (cube0 _))).symm.trans
    (congrArg _ ((sphere0_map_some _ _).trans (congrArg some (cube0_eq c).symm)))

def rightLift {Z : SymmetricSpectrum SPt} (β : RightTwistedPairing 0 X S0 Z) : X ⟶ Z where
  app n := ofVertex (rVertex β n)
  act n γ := toLevel_zero_injective (by
    rw [Functor.map_comp, Functor.map_comp, rKey β n _ (cube0 _)]
    have := β.equivariant n n rfl γ 1 (op (SimplexCategory.mk 0)) (someS (cube0 _))
    rw [blockSum_zero_right] at this
    exact this)
  σ n := by
    ext j t
    have := β.σ n j (someS (cube0 j)) t
    rw [blockSum_one_shuffle, toLevel_act_one] at this
    change levelHom ((X.σ n).app j t) ≫ (toLevel SPt j).map (ofVertex (rVertex β (n + 1))) =
      (toLevel SPt j).map (ofVertex (rVertex β n)) ≫ levelHom ((Z.σ n).app j t)
    rw [rKey β n j (cube0 j), rKey β (n + 1) j (cube0 j)]
    exact (congrArg (levelHom ((X.σ n).app j t) ≫ ·)
      (Category.comp_id (obj := EnrichedLevel SPt j) _)).symm.trans this.symm

variable (X)

def rightUnitSmash : RightTwistedSmash 0 X S0 where
  pt := X
  ι := rightUnitPairing X
  universal Z β := by
    refine ⟨rightLift β, fun n k h j l => ?_, fun g hg => hom_ext_of_app fun n => ?_⟩
    · subst h
      cases l with
      | none =>
        exact (level_zero_comp _).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (β.base n n rfl) j) PUnit.unit).symm
      | some c =>
        exact (Functor.functorHom_ext fun d f => rfl).trans (rKey β n j c)
    · have e := hg n n rfl (op (SimplexCategory.mk 0)) (someS (cube0 _))
      have e' : (toLevel SPt (op (SimplexCategory.mk 0))).map (Hom.app g n) = rVertex β n :=
        (Functor.functorHom_ext fun d f => rfl).trans e
      exact (ofVertex_toLevel _).symm.trans (congrArg ofVertex e')

end RightTwisted

def rightPairingSphere :
    RightTwistedPairing 0 sphereSpectrumSPt S0 sphereSpectrumSPt :=
  rightUnitPairing sphereSpectrumSPt

def rightSmashSphere : RightTwistedSmash 0 sphereSpectrumSPt S0 :=
  rightUnitSmash sphereSpectrumSPt



theorem append_cast {p q k : ℕ} (h : p + q = k) {α β : Type} (v : Fin p → α) (w : Fin q → α)
    (F : α → β) (i : Fin k) :
    F (Fin.append v w (Fin.cast h.symm i)) = Fin.append (fun j => F (v j)) (fun j => F (w j))
      (Fin.cast h.symm i) := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) (Fin.cast h.symm i)
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]

theorem mul_map {p q k : ℕ} (h : p + q = k) {d e : SimplexCategoryᵒᵖ} (g : d ⟶ e)
    (x : Option (SSet.OpenCube.{0} p d)) (a : Option (SSet.OpenCube.{0} q d)) :
    SSet.OpenCube.mul h (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map g (v i)) x)
      (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map g (v i)) a) =
      SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map g (v i))
        (SSet.OpenCube.mul h x a) := by
  cases x with
  | none => rfl
  | some v =>
    cases a with
    | none =>
      generalize SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map g (v i)) (some v) = y
      cases y <;> rfl
    | some w =>
      change Option.bind (SSet.OpenCube.normalize _) (fun v' => Option.map _
        (SSet.OpenCube.normalize _)) = SSet.OpenCube.normalize _
      by_cases hv : ∀ i, SSet.CubeInterior e ((Δ[1] : SSet.{0}).map g (v.1 i))
      · by_cases hw : ∀ i, SSet.CubeInterior e ((Δ[1] : SSet.{0}).map g (w.1 i))
        · rw [normalize_of ⟨_, hv⟩, normalize_of ⟨_, hw⟩]
          refine Eq.trans ?_ (normalize_of ⟨_, fun i => ?_⟩).symm
          · exact congrArg some (Subtype.ext (funext fun i =>
              (append_cast h v.1 w.1 (fun t => (Δ[1] : SSet.{0}).map g t) i).symm))
          · exact (congrArg (SSet.CubeInterior e) (append_cast h v.1 w.1
              (fun t => (Δ[1] : SSet.{0}).map g t) i)).mpr
                ((SSet.OpenCube.append h ⟨_, hv⟩ ⟨_, hw⟩).2 i)
        · rw [normalize_of ⟨_, hv⟩, normalize_of_not _ hw]
          refine (normalize_of_not _ fun hh => hw fun i => ?_).symm
          have := hh (Fin.cast h (Fin.natAdd p i))
          simpa only [SSet.OpenCube.append, Fin.cast_cast, Fin.cast_eq_self, Fin.append_right]
            using this
      · rw [normalize_of_not _ hv]
        refine (normalize_of_not _ fun hh => hv fun i => ?_).symm
        have := hh (Fin.cast h (Fin.castAdd q i))
        simpa only [SSet.OpenCube.append, Fin.cast_cast, Fin.cast_eq_self, Fin.append_left]
          using this

theorem interior_snoc {n : ℕ} {k : SimplexCategoryᵒᵖ} (v : SSet.OpenCube.{0} n k)
    {t : (Δ[1] : SSet.{0}).obj k} (ht : SSet.CubeInterior k t) :
    ∀ i, SSet.CubeInterior k (Fin.snoc (α := fun _ => _) v.1 t i) :=
  fun i => Fin.lastCases (by simpa only [Fin.snoc_last] using ht)
    (fun i => by simpa only [Fin.snoc_castSucc] using v.2 i) i

theorem mul_snoc {p q : ℕ} {d : SimplexCategoryᵒᵖ} (x : Option (SSet.OpenCube.{0} p d))
    (b : Option (SSet.OpenCube.{0} q d)) (t : (Δ[1] : SSet.{0}).obj d) :
    SSet.OpenCube.mul (rfl : p + (q + 1) = p + (q + 1)) x
        (SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v t) b) =
      SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v t)
        (SSet.OpenCube.mul (rfl : p + q = p + q) x b) := by
  cases x with
  | none => rfl
  | some v =>
    cases b with
    | none => rfl
    | some w =>
      change Option.map _ (SSet.OpenCube.normalize _) = SSet.OpenCube.normalize _
      by_cases ht : SSet.CubeInterior d t
      · rw [normalize_of ⟨_, interior_snoc w ht⟩]
        refine Eq.trans ?_ (normalize_of ⟨_, interior_snoc (SSet.OpenCube.append rfl v w) ht⟩).symm
        refine congrArg some (Subtype.ext (funext fun i => ?_))
        change Fin.append v.1 (Fin.snoc (α := fun _ => _) w.1 t) (Fin.cast rfl i) =
          Fin.snoc (α := fun _ => _) (fun i => Fin.append v.1 w.1 (Fin.cast rfl i)) t i
        simp only [Fin.cast_eq_self]
        exact congrFun (Fin.append_snoc v.1 w.1 t) i
      · rw [normalize_of_not _ fun hh => ht (by simpa only [Fin.snoc_last] using hh (Fin.last q))]
        exact (normalize_of_not _ fun hh => ht (by
          simpa only [Fin.snoc_last] using hh (Fin.last (p + q)))).symm

theorem snoc_map {n : ℕ} {d e : SimplexCategoryᵒᵖ} (g : d ⟶ e) (t : (Δ[1] : SSet.{0}).obj d)
    (x : Option (SSet.OpenCube.{0} n d)) :
    SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map g t))
        (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map g (v i)) x) =
      SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map g (v i))
        (SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v t) x) := by
  have e1 := lift_lift (fun v i => (Δ[1] : SSet.{0}).map g (v i))
    (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map g t))
    (interior_of_snoc (t := (Δ[1] : SSet.{0}).map g t)) x
  have e2 := lift_lift (fun v => Fin.snoc (α := fun _ => _) v t)
    (fun v i => (Δ[1] : SSet.{0}).map g (v i)) (fun v h i => interior_of_map g _ (h i)) x
  exact e1.trans (Eq.trans (congrArg (SSet.OpenCube.lift · x) (funext fun v =>
    (Fin.comp_snoc _ v t).symm)) e2.symm)

theorem perm_map {n : ℕ} {d e : SimplexCategoryᵒᵖ} (g : d ⟶ e) (τ : Equiv.Perm (Fin n))
    (x : Option (SSet.OpenCube.{0} n d)) :
    SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map g (v i))
        (SSet.OpenCube.lift (fun v i => v (τ.symm i)) x) =
      SSet.OpenCube.lift (fun v i => v (τ.symm i))
        (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map g (v i)) x) :=
  (lift_lift _ _ (fun _ h i => interior_of_map g _ (h i)) x).trans
    (lift_lift (fun v i => (Δ[1] : SSet.{0}).map g (v i)) (fun v i => v (τ.symm i))
      (interior_of_perm τ) x).symm

def concat (p q k : ℕ) (h : p + q = k) : SSet.sphereLevel.{0} q ⟶ (sph p ⟶[SSet.{0}] sph k) :=
  (Functor.functorHomEquiv (sph p) (sph k) (SSet.sphereLevel.{0} q)).symm
    { app := fun _ a => ⟨fun x => SSet.OpenCube.mul h x a, rfl⟩
      naturality := fun g a => Pointed.Hom.ext (funext fun x => mul_map h g x a) }

abbrev S0C : Action SPt (Equiv.Perm (Fin 0)) := Action.trivial _ (sph 0)

theorem perm_mul_cube0 {n : ℕ} {d : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin 0))
    (τ : Equiv.Perm (Fin n)) (c : SSet.OpenCube.{0} 0 d) (b : Option (SSet.OpenCube.{0} n d)) :
    SSet.OpenCube.mul (rfl : 0 + n = 0 + n) (some c)
        (SSet.OpenCube.lift (fun v i => v (τ.symm i)) b) =
      SSet.OpenCube.lift (fun v i => v ((Equiv.Perm.blockSum 0 n (γ, τ)).symm i))
        (SSet.OpenCube.mul (rfl : 0 + n = 0 + n) (some c) b) := by
  cases b with
  | none => rfl
  | some w =>
    change Option.map _ (SSet.OpenCube.normalize _) = SSet.OpenCube.normalize _
    rw [normalize_of ⟨_, fun i => w.2 (τ.symm i)⟩]
    refine Eq.trans ?_ (normalize_of ⟨_, fun i =>
      (SSet.OpenCube.append rfl c w).2 ((Equiv.Perm.blockSum 0 n (γ, τ)).symm i)⟩).symm
    refine congrArg some (Subtype.ext (funext fun i => ?_))
    obtain ⟨j, rfl⟩ : ∃ j : Fin n, i = Fin.natAdd 0 j :=
      ⟨⟨i.1, by have := i.2; omega⟩, Fin.ext (by simp only [Fin.natAdd, zero_add])⟩
    change Fin.append c.1 (fun i => w.1 (τ.symm i)) (Fin.cast rfl (Fin.natAdd 0 j)) =
      Fin.append c.1 w.1 (Fin.cast rfl ((Equiv.Perm.blockSum 0 n (γ, τ)).symm (Fin.natAdd 0 j)))
    rw [blockSum_symm_natAdd]
    simp only [Fin.cast_eq_self, Fin.append_right]

def leftPairingSphere :
    LeftTwistedPairing 0 S0C SSet.SymmetricSpectrum.sphereSpectrum.{0} sphereSpectrumSPt where
  f n := concat 0 n (0 + n) rfl
  base n := by
    ext j u
    apply Functor.functorHom_ext
    intro d f
    exact Pointed.Hom.ext (funext fun x => by cases x <;> rfl)
  equivariant n γ τ j a := by
    apply Functor.functorHom_ext
    intro d f
    refine Pointed.Hom.ext (funext fun x => ?_)
    change SSet.OpenCube.mul rfl x (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map f (v i))
        (SSet.OpenCube.lift (fun v i => v (τ.symm i)) a)) =
      SSet.OpenCube.lift (fun v i => v ((Equiv.Perm.blockSum 0 n (γ, τ)).symm i))
        (SSet.OpenCube.mul rfl x (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map f (v i)) a))
    refine (congrArg (SSet.OpenCube.mul rfl x) (perm_map f τ a)).trans ?_
    cases x with
    | none => rfl
    | some c => exact perm_mul_cube0 γ τ c _
  σ n j a t := by
    apply Functor.functorHom_ext
    intro d f
    refine Pointed.Hom.ext (funext fun x => ?_)
    change SSet.OpenCube.mul rfl x (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map f (v i))
        (SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v t) a)) =
      SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map f t))
        (SSet.OpenCube.mul rfl x (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map f (v i)) a))
    exact (congrArg (SSet.OpenCube.mul rfl x) (snoc_map f t a).symm).trans (mul_snoc x _ _)


theorem blockSum_castAdd {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (j : Fin n) : Equiv.Perm.blockSum n m (γ, τ) (Fin.castAdd m j) = Fin.castAdd m (γ j) := by
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]

theorem blockSum_natAdd {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (j : Fin m) : Equiv.Perm.blockSum n m (γ, τ) (Fin.natAdd n j) = Fin.natAdd n (τ j) := by
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]

theorem blockShuffleTo_val (a b k : ℕ) (h : a + b = k) (i : Fin k) :
    (Equiv.Perm.blockShuffleTo a b k h i : ℕ) = if (i : ℕ) < a then i + b else i - a := by
  obtain ⟨i, hi⟩ := i
  simp only [Equiv.Perm.blockShuffleTo, Equiv.permCongr_apply, finCongr_apply, finCongr_symm,
    Fin.val_cast, Equiv.Perm.blockShuffle, Equiv.trans_apply, Fin.cast_mk]
  split_ifs with h'
  · rw [finAddFlip_apply_mk_left h']; exact Nat.add_comm b i
  · rw [finAddFlip_apply_mk_right (not_lt.1 h') (by omega)]

theorem cast_natAdd_succ (p q : ℕ) (b : Fin q) :
    Fin.cast (Nat.add_right_comm p 1 q).symm (Fin.natAdd p b.succ) = Fin.natAdd (p + 1) b := by
  refine Fin.ext ?_
  rw [Fin.val_cast, Fin.val_natAdd, Fin.val_natAdd, Fin.val_succ]
  omega

abbrev shufπ (p q : ℕ) : Equiv.Perm (Fin (p + (q + 1))) :=
  Equiv.Perm.blockSum p (q + 1) (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q))

theorem shufπ_natAdd_zero (p q : ℕ) : shufπ p q (Fin.natAdd p 0) = Fin.last (p + q) := by
  rw [blockSum_natAdd]
  exact Fin.ext (by simp only [Fin.val_natAdd, blockShuffleTo_val, Fin.val_zero, Nat.lt_one_iff,
    if_true, zero_add, Fin.val_last])

theorem shufπ_natAdd_succ (p q : ℕ) (b : Fin q) :
    shufπ p q (Fin.natAdd p b.succ) = (Fin.natAdd p b).castSucc := by
  rw [blockSum_natAdd]
  refine Fin.ext ?_
  simp only [Fin.val_natAdd, blockShuffleTo_val, Fin.val_succ, Fin.val_castSucc]
  rw [if_neg (by omega)]
  omega

theorem shufπ_castAdd (p q : ℕ) (a : Fin p) :
    shufπ p q (Fin.castAdd (q + 1) a) = Fin.castAdd (q + 1) a :=
  (blockSum_castAdd _ _ a).trans rfl

theorem shuffle_mul {p q : ℕ} {d : SimplexCategoryᵒᵖ} (x : Option (SSet.OpenCube.{0} p d))
    (a : Option (SSet.OpenCube.{0} q d)) (t : (Δ[1] : SSet.{0}).obj d) :
    SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v t)
        (SSet.OpenCube.mul (rfl : p + q = p + q) x a) =
      SSet.OpenCube.lift (fun v i => v ((shufπ p q).symm i))
        (SSet.OpenCube.mul (Nat.add_right_comm p 1 q)
          (SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v t) x) a) := by
  cases x with
  | none => rfl
  | some v =>
    cases a with
    | none =>
      change none = SSet.OpenCube.lift _ (SSet.OpenCube.mul _ (SSet.OpenCube.normalize _) none)
      generalize SSet.OpenCube.normalize (Fin.snoc (α := fun _ => _) v.1 t) = y
      cases y <;> rfl
    | some w =>
      change SSet.OpenCube.normalize _ = SSet.OpenCube.lift _
        (SSet.OpenCube.mul _ (SSet.OpenCube.normalize (Fin.snoc (α := fun _ => _) v.1 t)) _)
      by_cases ht : SSet.CubeInterior d t
      · rw [normalize_of ⟨_, interior_snoc v ht⟩]
        refine congrArg SSet.OpenCube.normalize (funext fun i => ?_)
        beta_reduce
        refine Fin.lastCases ?_ (fun i => Fin.addCases (fun a => ?_) (fun b => ?_) i) i
        · rw [Fin.snoc_last, (Equiv.symm_apply_eq _).2 (shufπ_natAdd_zero p q).symm]
          change t = Fin.append (Fin.snoc (α := fun _ => _) v.1 t) w.1
            (Fin.cast (Nat.add_right_comm p 1 q).symm
              (Fin.natAdd p (0 : Fin (q + 1)) : Fin (p + q + 1)))
          rw [show Fin.cast (Nat.add_right_comm p 1 q).symm
            (Fin.natAdd p (0 : Fin (q + 1)) : Fin (p + q + 1)) = Fin.castAdd q (Fin.last p) from
            Fin.ext rfl, Fin.append_left, Fin.snoc_last]
        · have e : (shufπ p q).symm (Fin.castAdd q a).castSucc = Fin.castAdd (q + 1) a :=
            (Equiv.symm_apply_eq _).2 ((shufπ_castAdd p q a).trans (Fin.ext rfl)).symm
          rw [Fin.snoc_castSucc, e]
          change Fin.append v.1 w.1 (Fin.castAdd q a) = Fin.append
            (Fin.snoc (α := fun _ => _) v.1 t) w.1
            (Fin.cast (Nat.add_right_comm p 1 q).symm (Fin.castAdd (q + 1) a))
          rw [show Fin.cast (Nat.add_right_comm p 1 q).symm (Fin.castAdd (q + 1) a) =
            Fin.castAdd q a.castSucc from Fin.ext rfl, Fin.append_left, Fin.append_left,
            Fin.snoc_castSucc]
        · rw [Fin.snoc_castSucc, (Equiv.symm_apply_eq _).2 (shufπ_natAdd_succ p q b).symm]
          change Fin.append v.1 w.1 (Fin.natAdd p b) = Fin.append
            (Fin.snoc (α := fun _ => _) v.1 t) w.1
            (Fin.cast (Nat.add_right_comm p 1 q).symm (Fin.natAdd p b.succ))
          rw [cast_natAdd_succ, Fin.append_right, Fin.append_right]
      · rw [normalize_of_not (Fin.snoc (α := fun _ => _) v.1 t) fun hh => ht (by
          simpa only [Fin.snoc_last] using hh (Fin.last p))]
        exact normalize_of_not (Fin.snoc (α := fun _ => _) (SSet.OpenCube.append rfl v w).1 t)
          fun hh => ht (by simpa only [Fin.snoc_last] using hh (Fin.last (p + q)))

theorem perm_mul {p q : ℕ} {d : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin p))
    (τ : Equiv.Perm (Fin q)) (x : Option (SSet.OpenCube.{0} p d))
    (b : Option (SSet.OpenCube.{0} q d)) :
    SSet.OpenCube.mul (rfl : p + q = p + q) (SSet.OpenCube.lift (fun v i => v (γ.symm i)) x)
        (SSet.OpenCube.lift (fun v i => v (τ.symm i)) b) =
      SSet.OpenCube.lift (fun v i => v ((Equiv.Perm.blockSum p q (γ, τ)).symm i))
        (SSet.OpenCube.mul (rfl : p + q = p + q) x b) := by
  cases x with
  | none => rfl
  | some v =>
    change SSet.OpenCube.mul rfl (SSet.OpenCube.normalize _) _ = _
    rw [normalize_of ⟨_, fun i => v.2 (γ.symm i)⟩]
    cases b with
    | none => rfl
    | some w =>
      change Option.map _ (SSet.OpenCube.normalize _) = SSet.OpenCube.normalize _
      rw [normalize_of ⟨_, fun i => w.2 (τ.symm i)⟩]
      refine Eq.trans ?_ (normalize_of ⟨_, fun i =>
        (SSet.OpenCube.append rfl v w).2 ((Equiv.Perm.blockSum p q (γ, τ)).symm i)⟩).symm
      refine congrArg some (Subtype.ext (funext fun i => ?_))
      change Fin.append (fun i => v.1 (γ.symm i)) (fun i => w.1 (τ.symm i)) i =
        Fin.append v.1 w.1 ((Equiv.Perm.blockSum p q (γ, τ)).symm i)
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · rw [blockSum_symm_castAdd, Fin.append_left, Fin.append_left]
      · rw [blockSum_symm_natAdd, Fin.append_right, Fin.append_right]

theorem permCongr_rfl {k : ℕ} (π : Equiv.Perm (Fin k)) :
    (finCongr (rfl : k = k)).permCongr π = π :=
  Equiv.ext fun _ => rfl

def concatBimorphism :
    Bimorphism sphereSpectrumSPt SSet.SymmetricSpectrum.sphereSpectrum.{0} sphereSpectrumSPt where
  b p q k h := concat p q k h
  base p q k h := by
    ext j u
    apply Functor.functorHom_ext
    intro d f
    exact Pointed.Hom.ext (funext fun x => by cases x <;> rfl)
  equivariant p q k h γ τ j a := by
    subst h
    rw [permCongr_rfl]
    apply Functor.functorHom_ext
    intro d f
    refine Pointed.Hom.ext (funext fun x => ?_)
    change SSet.OpenCube.mul rfl (SSet.OpenCube.lift (fun v i => v (γ.symm i)) x)
        (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map f (v i))
          (SSet.OpenCube.lift (fun v i => v (τ.symm i)) a)) =
      SSet.OpenCube.lift (fun v i => v ((Equiv.Perm.blockSum p q (γ, τ)).symm i))
        (SSet.OpenCube.mul rfl x (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map f (v i)) a))
    rw [perm_map f τ a]
    exact perm_mul γ τ x _
  σ_right p q j a t := by
    apply Functor.functorHom_ext
    intro d f
    refine Pointed.Hom.ext (funext fun x => ?_)
    change SSet.OpenCube.mul rfl x (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map f (v i))
        (SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v t) a)) =
      SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map f t))
        (SSet.OpenCube.mul rfl x (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map f (v i)) a))
    exact (congrArg (SSet.OpenCube.mul rfl x) (snoc_map f t a).symm).trans (mul_snoc x _ _)
  σ_left p q j a t := by
    apply Functor.functorHom_ext
    intro d f
    refine Pointed.Hom.ext (funext fun x => ?_)
    change SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map f t))
        (SSet.OpenCube.mul rfl x
          (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map f (v i)) a)) =
      SSet.OpenCube.lift (fun v i => v ((shufπ p q).symm i))
        (SSet.OpenCube.mul (Nat.add_right_comm p 1 q)
          (SSet.OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map f t)) x)
          (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map f (v i)) a))
    exact shuffle_mul x _ _


abbrev sphA : SSet.SymmetricSpectrum.{0} := SSet.SymmetricSpectrum.sphereSpectrum.{0}

abbrev someA {j : SimplexCategoryᵒᵖ} (c : SSet.OpenCube.{0} 0 j) : (sphA.X 0).obj j :=
  (some c : Option (SSet.OpenCube.{0} 0 j))

theorem mul_cube0 {p : ℕ} {d : SimplexCategoryᵒᵖ} (x : Option (SSet.OpenCube.{0} p d))
    (c : SSet.OpenCube.{0} 0 d) : SSet.OpenCube.mul (rfl : p + 0 = p) x (some c) = x := by
  cases x with
  | none => rfl
  | some v => exact congrArg some (Subtype.ext (funext fun i => Fin.append_left v.1 c.1 i))

theorem concat_zero_comp {p : ℕ} {W : SPt} {j : SimplexCategoryᵒᵖ} (c : SSet.OpenCube.{0} 0 j)
    (e : Quiver.Hom (V := EnrichedLevel SPt j) (sph p) W) :
    levelHom (C := SPt) ((concat p 0 p rfl).app j (someA c)) ≫ e = e :=
  Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x =>
    congrArg (e.app d f).toFun (mul_cube0 x _))

theorem concat_none_comp {p q k : ℕ} (h : p + q = k) {W : SPt} {j : SimplexCategoryᵒᵖ}
    (e : Quiver.Hom (V := EnrichedLevel SPt j) (sph k) W) :
    levelHom (C := SPt) ((concat p q k h).app j none) ≫ e = (toLevel SPt j).map 0 :=
  Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => by
    cases x <;> exact (e.app d f).map_point)

theorem actA_zero {j : SimplexCategoryᵒᵖ} (τ : Equiv.Perm (Fin 0)) (c : SSet.OpenCube.{0} 0 j) :
    (sphA.act 0 τ).hom.app j (someA c) = someA (cube0 j) :=
  (normalize_of ⟨_, fun i => i.elim0⟩).trans (congrArg some (cube0_eq _))

theorem sphA_σ_decomp {q : ℕ} {j : SimplexCategoryᵒᵖ} (u : SSet.OpenCube.{0} (q + 1) j) :
    (sphA.σ q).app j ⟨(some ⟨Fin.init u.1, fun _ => u.2 _⟩ : Option (SSet.OpenCube.{0} q j)),
      u.1 (Fin.last q)⟩ = (some u : Option (SSet.OpenCube.{0} (q + 1) j)) := by
  change SSet.OpenCube.normalize (Fin.snoc (α := fun _ => _) (Fin.init u.1) (u.1 (Fin.last q))) =
    some u
  rw [Fin.snoc_init_self]
  exact normalize_of u

section Smash

variable {Z : SymmetricSpectrum SPt} (β : Bimorphism sphereSpectrumSPt sphA Z)

abbrev bVertex (n : ℕ) : (sph n ⟶[SSet.{0}] Z.X n).obj (op (SimplexCategory.mk 0)) :=
  (β.b n 0 n rfl).app (op (SimplexCategory.mk 0)) (someA (cube0 _))

theorem bKey (n : ℕ) (j : SimplexCategoryᵒᵖ) (c : SSet.OpenCube.{0} 0 j) :
    (toLevel SPt j).map (ofVertex (bVertex β n)) = (β.b n 0 n rfl).app j (someA c) := by
  rw [toLevel_ofVertex]
  exact (NatTrans.naturality_apply (β.b n 0 n rfl) (toZero j) (someA (cube0 _))).symm.trans
    (congrArg _ ((sphere0_map_some _ _).trans (congrArg some (cube0_eq c).symm)))

def smashLift : sphereSpectrumSPt ⟶ Z where
  app n := ofVertex (bVertex β n)
  act n γ := toLevel_zero_injective (by
    rw [Functor.map_comp, Functor.map_comp]
    erw [bKey β n (op (SimplexCategory.mk 0)) (cube0 _)]
    have := β.equivariant n 0 n rfl γ 1 (op (SimplexCategory.mk 0)) (someA (cube0 _))
    rw [blockSum_zero_right, actA_zero] at this
    exact this)
  σ n := by
    ext j t
    have := β.σ_left n 0 j (someA (cube0 j)) t
    rw [blockSum_one_shuffle, toLevel_act_one] at this
    change levelHom ((sphereSpectrumSPt.σ n).app j t) ≫
        (toLevel SPt j).map (ofVertex (bVertex β (n + 1))) =
      (toLevel SPt j).map (ofVertex (bVertex β n)) ≫ levelHom ((Z.σ n).app j t)
    rw [bKey β n j (cube0 j), bKey β (n + 1) j (cube0 j)]
    exact (congrArg (levelHom ((sphereSpectrumSPt.σ n).app j t) ≫ ·)
      (Category.comp_id (obj := EnrichedLevel SPt j) _)).symm.trans this.symm

theorem smash_fac : ∀ q p j (a : (sphA.X q).obj j),
    levelHom (C := SPt) ((concat p q (p + q) rfl).app j a) ≫
        (toLevel SPt j).map (Hom.app (smashLift β) (p + q)) =
      levelHom (C := SPt) ((β.b p q (p + q) rfl).app j a) := by
  intro q
  induction q with
  | zero =>
    intro p j a
    cases a with
    | none =>
      exact (concat_none_comp rfl _).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (β.base p 0 p rfl) j) PUnit.unit).symm
    | some c => exact (concat_zero_comp c _).trans (bKey β p j c)
  | succ q ih =>
    intro p j a
    cases a with
    | none =>
      exact (concat_none_comp rfl _).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (β.base p (q + 1) _ rfl) j)
          PUnit.unit).symm
    | some u =>
      rw [← sphA_σ_decomp u]
      have h1 := SmashProductSanity.push_σ (smashLift β) (p + q) j (u.1 (Fin.last q))
        (concatBimorphism.σ_right p q j (some ⟨Fin.init u.1, fun i => u.2 _⟩) (u.1 (Fin.last q)))
      have h2 : levelHom (C := SPt) ((concatBimorphism.b p q (p + q) rfl).app j
          (some ⟨Fin.init u.1, fun i => u.2 _⟩)) ≫
            (toLevel SPt j).map (Hom.app (smashLift β) (p + q)) =
          levelHom (C := SPt) ((β.b p q (p + q) rfl).app j
            (some ⟨Fin.init u.1, fun i => u.2 _⟩)) := ih p j _
      erw [h2] at h1
      exact h1.trans (β.σ_right p q j (some ⟨Fin.init u.1, fun i => u.2 _⟩)
        (u.1 (Fin.last q))).symm

end Smash

def sphereSmashProduct : SmashProduct sphereSpectrumSPt sphA where
  pt := sphereSpectrumSPt
  ι := concatBimorphism
  universal Z β := by
    refine ⟨smashLift β, fun p q k h j a => ?_, fun g hg => hom_ext_of_app fun n => ?_⟩
    · subst h
      exact smash_fac β q p j a
    · have e := hg n 0 n rfl (op (SimplexCategory.mk 0)) (someA (cube0 _))
      have e' : (toLevel SPt (op (SimplexCategory.mk 0))).map (Hom.app g n) = bVertex β n :=
        (concat_zero_comp _ _).symm.trans e
      exact (ofVertex_toLevel _).symm.trans (congrArg ofVertex e')


section LeftTwisted

variable {Z : SymmetricSpectrum SPt} (β : LeftTwistedPairing 0 S0C sphA Z)

def lev (n : ℕ) (d : SimplexCategoryᵒᵖ) (w : (sphA.X n).obj d) : Z.X (0 + n) |>.obj d :=
  ((levelHom (C := SPt) ((β.f n).app d w)).app d (𝟙 d)).toFun
    (some (cube0 d) : Option (SSet.OpenCube.{0} 0 d))

theorem lev_face (n : ℕ) {j d : SimplexCategoryᵒᵖ} (f : j ⟶ d) (a : (sphA.X n).obj j)
    (c : SSet.OpenCube.{0} 0 d) :
    ((levelHom (C := SPt) ((β.f n).app j a)).app d f).toFun
      (some c : Option (SSet.OpenCube.{0} 0 d)) = lev β n d ((sphA.X n).map f a) := by
  have h1 := NatTrans.naturality_apply (β.f n) f a
  unfold lev
  rw [h1, cube0_eq c]
  change _ = ((levelHom (C := SPt) ((β.f n).app j a)).app d (f ≫ 𝟙 d)).toFun _
  rw [Category.comp_id]

def levHom (n : ℕ) : sph n ⟶ Z.X (0 + n) where
  app d := ⟨lev β n d, (congrArg (fun e : (S0C.V ⟶[SSet.{0}] Z.X (0 + n)).obj d =>
    ((levelHom (C := SPt) e).app d (𝟙 d)).toFun (some (cube0 d) : Option (SSet.OpenCube.{0} 0 d)))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (β.base n) d) PUnit.unit)).trans rfl⟩
  naturality d d' φ := Pointed.Hom.ext (funext fun w => by
    have h4 := congrArg (fun e => Pointed.Hom.toFun e
      (some (cube0 d) : Option (SSet.OpenCube.{0} 0 d)))
      ((levelHom (C := SPt) ((β.f n).app d w)).naturality φ (𝟙 d))
    refine (lev_face β n φ w (cube0 d')).symm.trans (Eq.trans ?_ h4)
    change _ = ((levelHom (C := SPt) ((β.f n).app d w)).app d' (𝟙 d ≫ φ)).toFun
      ((SSet.sphereLevel.{0} 0).map φ (some (cube0 d)))
    rw [Category.id_comp, sphere0_map_some])

theorem levHom_act (n : ℕ) (γ : Equiv.Perm (Fin n)) :
    (sphereSpectrumSPt.act n γ).hom ≫ levHom β n =
      levHom β n ≫ (Z.act (0 + n) (Equiv.Perm.blockSum 0 n (1, γ))).hom :=
  NatTrans.ext (funext fun d => Pointed.Hom.ext (funext fun w =>
    congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt d) S0C.V (Z.X (0 + n)) =>
      (e.app d (𝟙 d)).toFun (some (cube0 d) : Option (SSet.OpenCube.{0} 0 d)))
      (β.equivariant n 1 γ d w)))

theorem levHom_σ (n : ℕ) :
    sphereSpectrumSPt.σ n ≫ eHomWhiskerLeft SSet.{0} (sph n) (levHom β (n + 1)) =
      Z.σ (0 + n) ≫ eHomWhiskerRight SSet.{0} (levHom β n) (Z.X (0 + n + 1)) := by
  ext j t
  change levelHom ((sphereSpectrumSPt.σ n).app j t) ≫ (toLevel SPt j).map (levHom β (n + 1)) =
    (toLevel SPt j).map (levHom β n) ≫ levelHom ((Z.σ (0 + n)).app j t)
  refine Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => ?_)
  have hσ : lev β (n + 1) d ((sphA.σ n).app d ⟨x, (Δ[1] : SSet.{0}).map f t⟩) =
      ((levelHom (C := SPt) ((Z.σ (0 + n)).app d ((Δ[1] : SSet.{0}).map f t))).app d
        (𝟙 d)).toFun (lev β n d x) :=
    congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt d) S0C.V (Z.X (0 + n + 1)) =>
      (e.app d (𝟙 d)).toFun (some (cube0 d) : Option (SSet.OpenCube.{0} 0 d)))
      (β.σ n d x ((Δ[1] : SSet.{0}).map f t))
  refine hσ.trans ?_
  rw [NatTrans.naturality_apply (Z.σ (0 + n)) f t]
  change ((levelHom (C := SPt) ((Z.σ (0 + n)).app j t)).app d (f ≫ 𝟙 d)).toFun _ = _
  rw [Category.comp_id]
  rfl

end LeftTwisted

theorem tr_act (Z : SymmetricSpectrum SPt) {m m' : ℕ} (e : m = m') (π : Equiv.Perm (Fin m)) :
    (Z.act m π).hom ≫ eqToHom (congrArg Z.X e) =
      eqToHom (congrArg Z.X e) ≫ (Z.act m' ((finCongr e).permCongr π)).hom := by
  subst e
  rw [permCongr_rfl, eqToHom_refl, Category.comp_id, Category.id_comp]

theorem tr_σ (Z : SymmetricSpectrum SPt) {m m' : ℕ} (e : m = m') :
    Z.σ m ≫ eHomWhiskerLeft SSet.{0} (Z.X m) (eqToHom (congrArg Z.X (congrArg (· + 1) e))) =
      Z.σ m' ≫ eHomWhiskerRight SSet.{0} (eqToHom (congrArg Z.X e)) (Z.X (m' + 1)) := by
  subst e
  simp only [eqToHom_refl, eHomWhiskerLeft_id, eHomWhiskerRight_id, Category.comp_id]

theorem perm_transport {n : ℕ} (γ : Equiv.Perm (Fin n)) :
    (finCongr (zero_add n)).permCongr (Equiv.Perm.blockSum 0 n (1, γ)) = γ := by
  refine Equiv.ext fun i => ?_
  rw [Equiv.permCongr_apply, finCongr_symm]
  have hi : (finCongr (zero_add n).symm) i = Fin.natAdd 0 i := Fin.ext (by simp)
  rw [hi, blockSum_natAdd]
  exact Fin.ext (by simp)

def castOpt {m m' : ℕ} (e : m = m') {d : SimplexCategoryᵒᵖ} :
    Option (SSet.OpenCube.{0} m d) → Option (SSet.OpenCube.{0} m' d) :=
  Option.map fun v => ⟨fun i => v.1 (Fin.cast e.symm i), fun _ => v.2 _⟩

theorem castOpt_castOpt {m m' : ℕ} (e : m = m') (e' : m' = m) {d : SimplexCategoryᵒᵖ}
    (y : Option (SSet.OpenCube.{0} m d)) : castOpt e' (castOpt e y) = y := by
  cases y <;> rfl

theorem mul_castOpt {n : ℕ} {d : SimplexCategoryᵒᵖ} (c : SSet.OpenCube.{0} 0 d)
    (b : Option (SSet.OpenCube.{0} n d)) :
    SSet.OpenCube.mul (rfl : 0 + n = 0 + n) (some c) b = castOpt (zero_add n).symm b := by
  cases b with
  | none => rfl
  | some w =>
    refine congrArg some (Subtype.ext (funext fun i => ?_))
    obtain ⟨j, rfl⟩ : ∃ j : Fin n, i = Fin.natAdd 0 j :=
      ⟨⟨i.1, by have := i.2; omega⟩, Fin.ext (by simp only [Fin.natAdd, zero_add])⟩
    change Fin.append c.1 w.1 (Fin.cast rfl (Fin.natAdd 0 j)) = w.1 (Fin.cast _ (Fin.natAdd 0 j))
    rw [Fin.cast_eq_self, Fin.append_right]
    exact congrArg w.1 (Fin.ext (by simp))

theorem app_congr_of {A B : SymmetricSpectrum SPt} {F G : A ⟶ B} {m m' : ℕ} (e : m = m')
    (h : Hom.app F m = Hom.app G m) : Hom.app F m' = Hom.app G m' := by
  subst e
  exact h

section LeftTwisted

variable {Z : SymmetricSpectrum SPt} (β : LeftTwistedPairing 0 S0C sphA Z)

abbrev trE (Z : SymmetricSpectrum SPt) (k : ℕ) : Z.X (0 + k) ⟶ Z.X k :=
  eqToHom (congrArg Z.X (zero_add k))

theorem leftLift_act (k : ℕ) (γ : Equiv.Perm (Fin k)) :
    (sphereSpectrumSPt.act k γ).hom ≫ (levHom β k ≫ trE Z k) =
      (levHom β k ≫ trE Z k) ≫ (Z.act k γ).hom := by
  have h2 := tr_act Z (zero_add k) (Equiv.Perm.blockSum 0 k (1, γ))
  rw [perm_transport] at h2
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ trE Z k) (levHom_act β k γ)).trans ((Category.assoc _ _ _).trans
      ((congrArg (levHom β k ≫ ·) h2).trans (Category.assoc _ _ _).symm)))

theorem leftLift_σ (k : ℕ) :
    sphereSpectrumSPt.σ k ≫ eHomWhiskerLeft SSet.{0} (sph k) (levHom β (k + 1) ≫ trE Z (k + 1)) =
      Z.σ k ≫ eHomWhiskerRight SSet.{0} (levHom β k ≫ trE Z k) (Z.X (k + 1)) := by
  have T : Z.σ (0 + k) ≫ eHomWhiskerLeft SSet.{0} (Z.X (0 + k)) (trE Z (k + 1)) =
      Z.σ k ≫ eHomWhiskerRight SSet.{0} (trE Z k) (Z.X (k + 1)) := tr_σ Z (zero_add k)
  calc sphereSpectrumSPt.σ k ≫ eHomWhiskerLeft SSet.{0} (sph k) (levHom β (k + 1) ≫ trE Z (k + 1))
      = sphereSpectrumSPt.σ k ≫ (eHomWhiskerLeft SSet.{0} (sph k) (levHom β (k + 1)) ≫
          eHomWhiskerLeft SSet.{0} (sph k) (trE Z (k + 1))) :=
        congrArg (sphereSpectrumSPt.σ k ≫ ·) (eHomWhiskerLeft_comp _ _ _ _)
    _ = (sphereSpectrumSPt.σ k ≫ eHomWhiskerLeft SSet.{0} (sph k) (levHom β (k + 1))) ≫
          eHomWhiskerLeft SSet.{0} (sph k) (trE Z (k + 1)) := (Category.assoc _ _ _).symm
    _ = (Z.σ (0 + k) ≫ eHomWhiskerRight SSet.{0} (levHom β k) (Z.X (0 + k + 1))) ≫
          eHomWhiskerLeft SSet.{0} (sph k) (trE Z (k + 1)) := by rw [levHom_σ]
    _ = Z.σ (0 + k) ≫ (eHomWhiskerLeft SSet.{0} (Z.X (0 + k)) (trE Z (k + 1)) ≫
          eHomWhiskerRight SSet.{0} (levHom β k) (Z.X (k + 1))) := by
        rw [Category.assoc, eHom_whisker_exchange]
    _ = (Z.σ k ≫ eHomWhiskerRight SSet.{0} (trE Z k) (Z.X (k + 1))) ≫
          eHomWhiskerRight SSet.{0} (levHom β k) (Z.X (k + 1)) := by
        rw [← Category.assoc, T]
    _ = Z.σ k ≫ eHomWhiskerRight SSet.{0} (levHom β k ≫ trE Z k) (Z.X (k + 1)) := by
        rw [Category.assoc, eHomWhiskerRight_comp]

def leftLift : sphereSpectrumSPt ⟶ Z where
  app k := levHom β k ≫ trE Z k
  act k γ := leftLift_act β k γ
  σ k := leftLift_σ β k

theorem levHom_cast {m m' : ℕ} (e : m = m') {d : SimplexCategoryᵒᵖ}
    (b : Option (SSet.OpenCube.{0} m d)) :
    ((levHom β m' ≫ eqToHom (congrArg (fun i => Z.X (0 + i)) e.symm)).app d).toFun
      (castOpt e b) = lev β m d b := by
  subst e
  cases b <;> rfl

theorem leftLift_eval (n : ℕ) {d : SimplexCategoryᵒᵖ} (c : SSet.OpenCube.{0} 0 d)
    (b : Option (SSet.OpenCube.{0} n d)) :
    ((Hom.app (leftLift β) (0 + n)).app d).toFun (SSet.OpenCube.mul rfl (some c) b) =
      lev β n d b := by
  rw [mul_castOpt]
  exact levHom_cast β (zero_add n).symm b

theorem left_fac (n : ℕ) (j : SimplexCategoryᵒᵖ) (a : (sphA.X n).obj j) :
    levelHom (C := SPt) ((leftPairingSphere.f n).app j a) ≫
        (toLevel SPt j).map (Hom.app (leftLift β) (0 + n)) =
      levelHom (C := SPt) ((β.f n).app j a) := by
  refine Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => ?_)
  cases x with
  | none =>
    exact ((Hom.app (leftLift β) (0 + n)).app d).map_point.trans
      ((levelHom (C := SPt) ((β.f n).app j a)).app d f).map_point.symm
  | some c =>
    exact (leftLift_eval β n c _).trans (lev_face β n f a c).symm

end LeftTwisted

def leftSmashSphere : LeftTwistedSmash 0 S0C sphA where
  pt := sphereSpectrumSPt
  ι := leftPairingSphere
  universal Z β := by
    refine ⟨leftLift β, fun n j a => left_fac β n j a, fun g' hg => hom_ext_of_app fun k => ?_⟩
    refine app_congr_of (zero_add k) ?_
    refine NatTrans.ext (funext fun d => Pointed.Hom.ext (funext fun y => ?_))
    have h : ((Hom.app g' (0 + k)).app d).toFun (SSet.OpenCube.mul rfl
        (some (cube0 d)) ((sphA.X k).map (𝟙 d) (castOpt (zero_add k) y))) =
        ((Hom.app (leftLift β) (0 + k)).app d).toFun (SSet.OpenCube.mul rfl
          (some (cube0 d)) ((sphA.X k).map (𝟙 d) (castOpt (zero_add k) y))) :=
      congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt d) S0C.V (Z.X (0 + k)) =>
        (e.app d (𝟙 d)).toFun (some (cube0 d) : Option (SSet.OpenCube.{0} 0 d)))
        ((hg k d (castOpt (zero_add k) y)).trans (left_fac β k d _).symm)
    rw [show (sphA.X k).map (𝟙 d) (castOpt (zero_add k) y) = castOpt (zero_add k) y from
      ConcreteCategory.congr_hom ((sphA.X k).map_id d) _, mul_castOpt] at h
    have e3 : castOpt (zero_add k).symm (castOpt (zero_add k) y) = y := castOpt_castOpt _ _ _
    exact (congrArg ((Hom.app g' (0 + k)).app d).toFun e3).symm.trans
      (h.trans (congrArg ((Hom.app (leftLift β) (0 + k)).app d).toFun e3))


section Concentrated

open CartesianMonoidalCategory

variable (K : SSet.{0})

def plusSPt (P : Type) : SPt where
  obj d := ⟨Option (P × K.obj d), none⟩
  map θ := ⟨Option.map fun p => (p.1, K.map θ p.2), rfl⟩
  map_id d := Pointed.Hom.ext (funext fun x => by
    cases x with
    | none => rfl
    | some p =>
      exact congrArg (fun k => some (p.1, k)) (ConcreteCategory.congr_hom (K.map_id d) p.2))
  map_comp f g := Pointed.Hom.ext (funext fun x => by
    cases x with
    | none => rfl
    | some p =>
      exact congrArg (fun k => some (p.1, k)) (ConcreteCategory.congr_hom (K.map_comp f g) p.2))

def plusSSet (P : Type) : SSet.{0} where
  obj d := Option (P × K.obj d)
  map θ := ↾Option.map fun p => (p.1, K.map θ p.2)
  map_id d := ConcreteCategory.hom_ext _ _ fun x => by
    cases x with
    | none => rfl
    | some p =>
      exact congrArg (fun k => some (p.1, k)) (ConcreteCategory.congr_hom (K.map_id d) p.2)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x => by
    cases x with
    | none => rfl
    | some p =>
      exact congrArg (fun k => some (p.1, k)) (ConcreteCategory.congr_hom (K.map_comp f g) p.2)

variable {K}

def plusIso {P : Type} (e : Equiv.Perm P) : plusSPt K P ≅ plusSPt K P where
  hom :=
    { app := fun _ => ⟨Option.map fun p => (e p.1, p.2), rfl⟩
      naturality := fun _ _ _ => Pointed.Hom.ext (funext fun x => by cases x <;> rfl) }
  inv :=
    { app := fun _ => ⟨Option.map fun p => (e.symm p.1, p.2), rfl⟩
      naturality := fun _ _ _ => Pointed.Hom.ext (funext fun x => by cases x <;> rfl) }
  hom_inv_id := NatTrans.ext (funext fun _ => Pointed.Hom.ext (funext fun x => by
    cases x with
    | none => rfl
    | some p => exact congrArg some (Prod.ext (e.symm_apply_apply p.1) rfl)))
  inv_hom_id := NatTrans.ext (funext fun _ => Pointed.Hom.ext (funext fun x => by
    cases x with
    | none => rfl
    | some p => exact congrArg some (Prod.ext (e.apply_symm_apply p.1) rfl)))

def plusAct {G : Type} [Group G] {P : Type} (ρ : G →* Equiv.Perm P) : G →* Aut (plusSPt K P) where
  toFun γ := plusIso (ρ γ)
  map_one' := Iso.ext (NatTrans.ext (funext fun _ => Pointed.Hom.ext (funext fun x => by
    cases x with
    | none => rfl
    | some p => exact congrArg some (Prod.ext (by rw [map_one]; rfl) rfl))))
  map_mul' γ δ := Iso.ext (NatTrans.ext (funext fun _ => Pointed.Hom.ext (funext fun x => by
    cases x with
    | none => rfl
    | some p => exact congrArg some (Prod.ext (by rw [map_mul]; rfl) rfl))))

theorem blockSum_zero_eq {n : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin 0)) :
    Equiv.Perm.blockSum n 0 (γ, τ) = γ :=
  (permCongr_rfl _).symm.trans (blockSum_zero_right γ τ)

variable (K)

def concSpec (P : ℕ → Type) (ρ : ∀ n, Equiv.Perm (Fin n) →* Equiv.Perm (P n)) :
    SymmetricSpectrum SPt where
  X n := plusSPt K (P n)
  act n := plusAct (ρ n)
  σ _ := toUnit _ ≫ eHomEquiv SSet.{0} 0
  σ_boundary _ := by
    rw [← Category.assoc]
    congr 1
  equivariant n m γ τ k v := by
    cases m with
    | zero =>
      rw [blockSum_zero_eq]
      exact (Category.comp_id (obj := EnrichedLevel SPt k) _).trans
        (Category.id_comp (obj := EnrichedLevel SPt k) _).symm
    | succ m => exact Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => rfl)

def concA : SSet.SymmetricSpectrum.{0} where
  X n := plusSSet K (PLift (n = 1))
  base n := { app := fun _ => ↾fun _ => none }
  act _ := 1
  act_base _ _ := rfl
  σ n := toUnit _ ≫ { app := fun _ => ↾fun _ => none }
  σ_base _ := rfl
  σ_boundary _ := rfl
  equivariant n m _ _ k x v := by cases m <;> rfl

abbrev Pt (n : ℕ) : Type := Subtype fun _ : Equiv.Perm (Fin n) => n = 2

def ptρ (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (Pt n) where
  toFun π :=
    { toFun := fun γ => ⟨π * γ.1, γ.2⟩
      invFun := fun γ => ⟨π⁻¹ * γ.1, γ.2⟩
      left_inv := fun γ => Subtype.ext (inv_mul_cancel_left π γ.1)
      right_inv := fun γ => Subtype.ext (mul_inv_cancel_left π γ.1) }
  map_one' := Equiv.ext fun γ => Subtype.ext (one_mul γ.1)
  map_mul' π π' := Equiv.ext fun γ => Subtype.ext (mul_assoc π π' γ.1)

def concPt : SymmetricSpectrum SPt := concSpec K Pt ptρ

abbrev sph0 : SPt := plusSPt (𝟙_ SSet.{0}) Unit

abbrev S0C1 : Action SPt (Equiv.Perm (Fin 1)) := Action.trivial _ sph0

def leftIncl (n : ℕ) : (concA K).X n ⟶ (sph0 ⟶[SSet.{0}] (concPt K).X (1 + n)) :=
  (Functor.functorHomEquiv sph0 ((concPt K).X (1 + n)) ((concA K).X n)).symm
    { app := fun d (a : Option (PLift (n = 1) × K.obj d)) =>
        ⟨fun (x : Option (Unit × (𝟙_ SSet.{0}).obj d)) => x.bind fun _ =>
          Option.map (fun p : PLift (n = 1) × _ =>
            ((⟨1, by have := p.1.down; omega⟩ : Pt (1 + n)), p.2)) a, rfl⟩
      naturality := fun {d d'} θ a => Pointed.Hom.ext (funext fun x => by
        cases x with
        | none => rfl
        | some c => cases a <;> rfl) }

def leftPairingConc : LeftTwistedPairing 1 S0C1 (concA K) (concPt K) where
  f := leftIncl K
  base n := by
    ext j u
    exact Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => by cases x <;> rfl)
  equivariant n γ τ j a := by
    refine Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => ?_)
    rcases x with _ | q
    · rfl
    rcases a with _ | ⟨⟨h⟩, k⟩
    · rfl
    subst h
    have e : Equiv.Perm.blockSum 1 1 (γ, τ) = 1 := by
      rw [Subsingleton.elim γ 1, Subsingleton.elim τ 1, Prod.mk_one_one, map_one]
    exact congrArg (fun π => some ((⟨π, rfl⟩ : Pt (1 + 1)), (K.map f) k))
      (by rw [e, mul_one])
  σ n j a t :=
    Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => by cases x <;> rfl)

section Lift

variable {K} {Z : SymmetricSpectrum SPt} (u : ∀ d, K.obj d → (Z.X 2).obj d)

def gfun (n : ℕ) (d : SimplexCategoryᵒᵖ) (x : Option (Pt n × K.obj d)) : (Z.X n).obj d :=
  match x with
  | none => ((Z.X n).obj d).point
  | some (γ, k) => ((eqToHom (congrArg Z.X γ.2.symm) ≫ (Z.act n γ.1).hom).app d).toFun (u d k)

theorem gfun_some (d : SimplexCategoryᵒᵖ) (γ : Equiv.Perm (Fin 2)) (k : K.obj d) :
    gfun u 2 d (some (⟨γ, rfl⟩, k)) = ((Z.act 2 γ).hom.app d).toFun (u d k) := by
  simp only [gfun, eqToHom_refl, Category.id_comp]

theorem gfun_one (d : SimplexCategoryᵒᵖ) (k : K.obj d) :
    gfun u 2 d (some (⟨1, rfl⟩, k)) = u d k := by
  rw [gfun_some, map_one]
  rfl

variable (hu : ∀ {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (k : K.obj d),
  u d' (K.map θ k) = ((Z.X 2).map θ).toFun (u d k))

def gHom (n : ℕ) : (concPt K).X n ⟶ Z.X n where
  app d := ⟨gfun u n d, rfl⟩
  naturality d d' θ := Pointed.Hom.ext (funext fun x => by
    rcases x with _ | ⟨⟨γ, h⟩, k⟩
    · exact ((Z.X n).map θ).map_point.symm
    subst h
    change gfun u 2 d' (some (⟨γ, rfl⟩, K.map θ k)) =
      ((Z.X 2).map θ).toFun (gfun u 2 d (some (⟨γ, rfl⟩, k)))
    rw [gfun_some, gfun_some, hu]
    exact congrArg (fun e => Pointed.Hom.toFun e (u d k)) ((Z.act 2 γ).hom.naturality θ))

variable (hσ : ∀ {j d : SimplexCategoryᵒᵖ} (f : j ⟶ d) (t : (Δ[1] : SSet.{0}).obj j) (k : K.obj d),
  ((levelHom (C := SPt) ((Z.σ 2).app j t)).app d f).toFun (u d k) = ((Z.X 3).obj d).point)

include hσ in
theorem σ_act_u {j d : SimplexCategoryᵒᵖ} (f : j ⟶ d) (t : (Δ[1] : SSet.{0}).obj j)
    (γ : Equiv.Perm (Fin 2)) (k : K.obj d) :
    ((levelHom (C := SPt) ((Z.σ 2).app j t)).app d f).toFun
      (((Z.act 2 γ).hom.app d).toFun (u d k)) = ((Z.X 3).obj d).point := by
  have h := congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt j) (Z.X 2) (Z.X (2 + 1)) =>
      (e.app d f).toFun (u d k)) (Z.equivariant 2 1 γ 1 j fun _ => t)
  refine h.trans ?_
  change ((Z.act 3 _).hom.app d).toFun
    (((levelHom (C := SPt) ((Z.σ 2).app j t)).app d f).toFun (u d k)) = _
  rw [hσ f t k]
  exact ((Z.act 3 _).hom.app d).map_point

def liftConc : concPt K ⟶ Z where
  app := gHom u hu
  act n γ := NatTrans.ext (funext fun d => Pointed.Hom.ext (funext fun x => by
    rcases x with _ | ⟨⟨γ', h⟩, k⟩
    · exact ((Z.act n γ).hom.app d).map_point.symm
    subst h
    change gfun u 2 d (some (⟨γ * γ', rfl⟩, k)) =
      ((Z.act 2 γ).hom.app d).toFun (gfun u 2 d (some (⟨γ', rfl⟩, k)))
    rw [gfun_some, gfun_some]
    exact congrArg (fun e : Aut (Z.X 2) => (e.hom.app d).toFun (u d k)) (map_mul (Z.act 2) γ γ')))
  σ n := by
    ext j t
    change levelHom (((concPt K).σ n).app j t) ≫ (toLevel SPt j).map (gHom u hu (n + 1)) =
      (toLevel SPt j).map (gHom u hu n) ≫ levelHom ((Z.σ n).app j t)
    refine Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => ?_)
    rcases x with _ | ⟨⟨γ, h⟩, k⟩
    · exact (((levelHom (C := SPt) ((Z.σ n).app j t)).app d f).map_point).symm
    subst h
    change ((Z.X 3).obj d).point = ((levelHom (C := SPt) ((Z.σ 2).app j t)).app d f).toFun
      (gfun u 2 d (some (⟨γ, rfl⟩, k)))
    rw [gfun_some]
    exact (σ_act_u u hσ f t γ k).symm

omit hu in
theorem conc_hom_ext {g g' : concPt K ⟶ Z}
    (h : ∀ d (k : K.obj d), ((Hom.app g 2).app d).toFun (some (⟨1, rfl⟩, k)) =
      ((Hom.app g' 2).app d).toFun (some (⟨1, rfl⟩, k))) : g = g' := by
  refine hom_ext_of_app fun n => NatTrans.ext (funext fun d => Pointed.Hom.ext (funext fun x => ?_))
  rcases x with _ | ⟨⟨γ, e⟩, k⟩
  · exact ((Hom.app g n).app d).map_point.trans ((Hom.app g' n).app d).map_point.symm
  subst e
  have h1 : (some (⟨γ, rfl⟩, k) : ((concPt K).X 2).obj d) =
      (((concPt K).act 2 γ).hom.app d).toFun (some (⟨1, rfl⟩, k)) :=
    congrArg (fun π => (some (⟨π, rfl⟩, k) : ((concPt K).X 2).obj d)) (mul_one γ).symm
  have h2 := congrArg (fun e => Pointed.Hom.toFun (e.app d) (some (⟨1, rfl⟩, k))) (Hom.act g 2 γ)
  have h3 := congrArg (fun e => Pointed.Hom.toFun (e.app d) (some (⟨1, rfl⟩, k))) (Hom.act g' 2 γ)
  change ((Hom.app g 2).app d).toFun _ = ((Hom.app g' 2).app d).toFun _
  rw [h1]
  exact h2.trans ((congrArg ((Z.act 2 γ).hom.app d).toFun (h d k)).trans h3.symm)

end Lift

section LeftUniversal

variable {K} {Z : SymmetricSpectrum SPt} (β : LeftTwistedPairing 1 S0C1 (concA K) Z)

abbrev one0 (d : SimplexCategoryᵒᵖ) : sph0.obj d :=
  (some ((), PUnit.unit) : Option (Unit × (𝟙_ SSet.{0}).obj d))

def lu (d : SimplexCategoryᵒᵖ) (a : ((concA K).X 1).obj d) : (Z.X (1 + 1)).obj d :=
  ((levelHom (C := SPt) ((β.f 1).app d a)).app d (𝟙 d)).toFun (one0 d)

theorem lu_face {j d : SimplexCategoryᵒᵖ} (f : j ⟶ d) (a : ((concA K).X 1).obj j) :
    ((levelHom (C := SPt) ((β.f 1).app j a)).app d f).toFun (one0 d) =
      lu β d (((concA K).X 1).map f a) := by
  have h1 := NatTrans.naturality_apply (β.f 1) f a
  unfold lu
  rw [h1]
  change _ = ((levelHom (C := SPt) ((β.f 1).app j a)).app d (f ≫ 𝟙 d)).toFun _
  rw [Category.comp_id]

theorem lu_nat {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (a : ((concA K).X 1).obj d) :
    lu β d' (((concA K).X 1).map θ a) = ((Z.X (1 + 1)).map θ).toFun (lu β d a) := by
  have h4 := congrArg (fun e => Pointed.Hom.toFun e (one0 d))
    ((levelHom (C := SPt) ((β.f 1).app d a)).naturality θ (𝟙 d))
  refine (lu_face β θ a).symm.trans (Eq.trans ?_ h4)
  change _ = ((levelHom (C := SPt) ((β.f 1).app d a)).app d' (𝟙 d ≫ θ)).toFun (one0 d')
  rw [Category.id_comp]

theorem σ_lu (d : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{0}).obj d) (a : ((concA K).X 1).obj d) :
    ((levelHom (C := SPt) ((Z.σ 2).app d t)).app d (𝟙 d)).toFun (lu β d a) =
      ((Z.X 3).obj d).point := by
  have h := congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt d) S0C1.V (Z.X (1 + (1 + 1))) =>
      (e.app d (𝟙 d)).toFun (one0 d)) (β.σ 1 d a t)
  have hb := congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt d) S0C1.V (Z.X (1 + 2)) =>
      (e.app d (𝟙 d)).toFun (one0 d))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (β.base 2) d) PUnit.unit)
  exact h.symm.trans (hb.trans rfl)

theorem σ_lu' {j d : SimplexCategoryᵒᵖ} (f : j ⟶ d) (t : (Δ[1] : SSet.{0}).obj j)
    (a : ((concA K).X 1).obj d) :
    ((levelHom (C := SPt) ((Z.σ 2).app j t)).app d f).toFun (lu β d a) =
      ((Z.X 3).obj d).point := by
  refine Eq.trans ?_ (σ_lu β d ((Δ[1] : SSet.{0}).map f t) a)
  rw [NatTrans.naturality_apply (Z.σ 2) f t]
  change _ = ((levelHom (C := SPt) ((Z.σ 2).app j t)).app d (f ≫ 𝟙 d)).toFun _
  rw [Category.comp_id]

def leftLiftConc : concPt K ⟶ Z :=
  liftConc (fun d k => lu β d (some (⟨rfl⟩, k))) (fun θ k => lu_nat β θ (some (⟨rfl⟩, k)))
    (fun f t k => σ_lu' β f t (some (⟨rfl⟩, k)))

theorem left_fac_conc (n : ℕ) (j : SimplexCategoryᵒᵖ) (a : ((concA K).X n).obj j) :
    levelHom (C := SPt) (((leftPairingConc K).f n).app j a) ≫
        (toLevel SPt j).map (Hom.app (leftLiftConc β) (1 + n)) =
      levelHom (C := SPt) ((β.f n).app j a) := by
  refine Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => ?_)
  rcases x with _ | q
  · exact ((levelHom (C := SPt) ((β.f n).app j a)).app d f).map_point.symm
  rcases a with _ | ⟨⟨h⟩, k⟩
  · exact (congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt j) S0C1.V (Z.X (1 + n)) =>
      (e.app d f).toFun (some q)) (ConcreteCategory.congr_hom
        (NatTrans.congr_app (β.base n) j) PUnit.unit)).symm
  subst h
  change gfun (fun d k => lu β d (some (⟨rfl⟩, k))) 2 d (some (⟨1, rfl⟩, K.map f k)) = _
  rw [gfun_one]
  exact (lu_face β f (some (⟨rfl⟩, k))).symm

end LeftUniversal

def leftSmashConc : LeftTwistedSmash 1 S0C1 (concA K) where
  pt := concPt K
  ι := leftPairingConc K
  universal Z β := by
    refine ⟨leftLiftConc β, fun n j a => left_fac_conc β n j a,
      fun g' hg => conc_hom_ext fun d k => ?_⟩
    have h3 := congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt d) S0C1.V (Z.X (1 + 1)) =>
      (e.app d (𝟙 d)).toFun (one0 d)) (hg 1 d (some (⟨rfl⟩, k)))
    refine Eq.trans ?_ (h3.trans (gfun_one (fun d k => lu β d (some (⟨rfl⟩, k))) d k).symm)
    change ((Hom.app g' 2).app d).toFun (some (⟨1, rfl⟩, k)) = ((Hom.app g' 2).app d).toFun
      (some (⟨1, rfl⟩, K.map (𝟙 d) k))
    rw [show K.map (𝟙 d) k = k from ConcreteCategory.congr_hom (K.map_id d) k]

abbrev sphere0' : PointedSSet.{0} :=
  Under.mk ({ app := fun _ => ↾fun _ => none } : 𝟙_ SSet.{0} ⟶ plusSSet (𝟙_ SSet.{0}) Unit)

abbrev S01 : Action PointedSSet.{0} (Equiv.Perm (Fin 1)) := Action.trivial _ sphere0'

def concX : SymmetricSpectrum SPt := concSpec K (fun n => PLift (n = 1)) fun _ => 1

def rightIncl (n k : ℕ) (h : n + 1 = k) :
    S01.V.right ⟶ ((concX K).X n ⟶[SSet.{0}] (concPt K).X k) :=
  (Functor.functorHomEquiv ((concX K).X n) ((concPt K).X k) S01.V.right).symm
    { app := fun d (l : Option (Unit × (𝟙_ SSet.{0}).obj d)) =>
        ⟨fun (x : Option (PLift (n = 1) × K.obj d)) => l.bind fun _ =>
          Option.map (fun p : PLift (n = 1) × _ =>
            ((⟨1, by have := p.1.down; omega⟩ : Pt k), p.2)) x, by cases l <;> rfl⟩
      naturality := fun _ l => Pointed.Hom.ext (funext fun x => by cases l <;> cases x <;> rfl) }

def rightPairingConc : RightTwistedPairing 1 (concX K) S01 (concPt K) where
  f := rightIncl K
  base n k h := by
    ext j u
    exact Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => rfl)
  equivariant n k h γ τ j l := by
    refine Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => ?_)
    rcases l with _ | q
    · rfl
    rcases x with _ | ⟨⟨hn⟩, kk⟩
    · rfl
    subst hn
    subst h
    have e : (finCongr rfl).permCongr (Equiv.Perm.blockSum 1 1 (γ, τ)) = 1 := by
      rw [permCongr_rfl, Subsingleton.elim γ 1, Subsingleton.elim τ 1, Prod.mk_one_one, map_one]
    exact congrArg (fun π => some ((⟨π, rfl⟩ : Pt (1 + 1)), kk)) (by rw [e, mul_one])
  σ n j l t :=
    Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => by cases l <;> rfl)

section RightUniversal

variable {K} {Z : SymmetricSpectrum SPt} (β : RightTwistedPairing 1 (concX K) S01 Z)

abbrev oneR (d : SimplexCategoryᵒᵖ) : S01.V.right.obj d :=
  (some ((), PUnit.unit) : Option (Unit × (𝟙_ SSet.{0}).obj d))

def ru (d : SimplexCategoryᵒᵖ) (x : ((concX K).X 1).obj d) : (Z.X 2).obj d :=
  ((levelHom (C := SPt) ((β.f 1 2 rfl).app d (oneR d))).app d (𝟙 d)).toFun x

theorem ru_face {j d : SimplexCategoryᵒᵖ} (f : j ⟶ d) (x : ((concX K).X 1).obj d) :
    ((levelHom (C := SPt) ((β.f 1 2 rfl).app j (oneR j))).app d f).toFun x = ru β d x := by
  have h1 := congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt d) ((concX K).X 1) (Z.X 2) =>
    (e.app d (𝟙 d)).toFun x) (NatTrans.naturality_apply (β.f 1 2 rfl) f (oneR j))
  refine Eq.trans ?_ h1.symm
  change _ = ((levelHom (C := SPt) ((β.f 1 2 rfl).app j (oneR j))).app d (f ≫ 𝟙 d)).toFun x
  rw [Category.comp_id]

theorem ru_nat {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (x : ((concX K).X 1).obj d) :
    ru β d' ((((concX K).X 1).map θ).toFun x) = ((Z.X 2).map θ).toFun (ru β d x) := by
  have h4 := congrArg (fun e => Pointed.Hom.toFun e x)
    ((levelHom (C := SPt) ((β.f 1 2 rfl).app d (oneR d))).naturality θ (𝟙 d))
  refine (ru_face β θ _).symm.trans (Eq.trans ?_ h4)
  change _ = ((levelHom (C := SPt) ((β.f 1 2 rfl).app d (oneR d))).app d' (𝟙 d ≫ θ)).toFun
    ((((concX K).X 1).map θ).toFun x)
  rw [Category.id_comp]

theorem σ_ru {j d : SimplexCategoryᵒᵖ} (f : j ⟶ d) (t : (Δ[1] : SSet.{0}).obj j)
    (x : ((concX K).X 1).obj d) :
    ((levelHom (C := SPt) ((Z.σ 2).app j t)).app d f).toFun (ru β d x) =
      ((Z.X 3).obj d).point := by
  have h := congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt j) ((concX K).X 1)
      (Z.X (1 + 1 + 1)) => (e.app d f).toFun x) (β.σ 1 j (oneR j) t)
  rw [← ru_face β f x]
  refine h.trans ?_
  change ((Z.act (1 + 1 + 1) _).hom.app d).toFun (((levelHom (C := SPt)
    ((β.f 2 (1 + 1 + 1) _).app j (oneR j))).app d f).toFun (((concX K).X 2).obj d).point) = _
  rw [Pointed.Hom.map_point, Pointed.Hom.map_point]

def rightLiftConc : concPt K ⟶ Z :=
  liftConc (fun d k => ru β d (some (⟨rfl⟩, k))) (fun θ k => ru_nat β θ (some (⟨rfl⟩, k)))
    (fun f t k => σ_ru β f t (some (⟨rfl⟩, k)))

theorem right_fac_conc (n k : ℕ) (h : n + 1 = k) (j : SimplexCategoryᵒᵖ)
    (l : S01.V.right.obj j) :
    levelHom (C := SPt) (((rightPairingConc K).f n k h).app j l) ≫
        (toLevel SPt j).map (Hom.app (rightLiftConc β) k) =
      levelHom (C := SPt) ((β.f n k h).app j l) := by
  refine Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => ?_)
  rcases l with _ | q
  · exact (congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt j) ((concX K).X n) (Z.X k) =>
      (e.app d f).toFun x) (ConcreteCategory.congr_hom
        (NatTrans.congr_app (β.base n k h) j) PUnit.unit)).symm
  rcases x with _ | ⟨⟨hn⟩, kk⟩
  · exact ((levelHom (C := SPt) ((β.f n k h).app j (some q))).app d f).map_point.symm
  subst hn
  subst h
  change gfun (fun d k => ru β d (some (⟨rfl⟩, k))) 2 d (some (⟨1, rfl⟩, kk)) = _
  rw [gfun_one]
  exact (ru_face β f (some (⟨rfl⟩, kk))).symm

end RightUniversal

def rightSmashConc : RightTwistedSmash 1 (concX K) S01 where
  pt := concPt K
  ι := rightPairingConc K
  universal Z β := by
    refine ⟨rightLiftConc β, fun n k h j l => right_fac_conc β n k h j l,
      fun g' hg => conc_hom_ext fun d k => ?_⟩
    have h3 := congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt d) ((concX K).X 1) (Z.X 2) =>
      (e.app d (𝟙 d)).toFun (some (⟨rfl⟩, k))) (hg 1 2 rfl d (oneR d))
    exact h3.trans (gfun_one (fun d k => ru β d (some (⟨rfl⟩, k))) d k).symm

end Concentrated

def leftSmashInterval : LeftTwistedSmash 1 S0C1 (concA Δ[1]) := leftSmashConc Δ[1]

def rightSmashInterval : RightTwistedSmash 1 (concX Δ[1]) S01 := rightSmashConc Δ[1]


section Induction

def c0 (d : SimplexCategoryᵒᵖ) : (Δ[1] : SSet.{0}).obj d :=
  (Δ[1] : SSet.{0}).map (toZero d) (SSet.stdSimplex.const 1 0 (op (SimplexCategory.mk 0)))

theorem c0_map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') :
    (Δ[1] : SSet.{0}).map θ (c0 d) = c0 d' := by
  unfold c0
  rw [← Functor.map_comp_apply, toZero_unique (toZero d ≫ θ)]

def IValid {k : ℕ} {d : SimplexCategoryᵒᵖ} (i : Fin k) (v : Fin k → (Δ[1] : SSet.{0}).obj d) :
    Prop :=
  v i = c0 d ∧ ∀ j, j ≠ i → SSet.CubeInterior d (v j)

abbrev ICell (k : ℕ) (d : SimplexCategoryᵒᵖ) : Type :=
  {p : Fin k × (Fin k → (Δ[1] : SSet.{0}).obj d) // IValid p.1 p.2}

open Classical in
def inorm {k : ℕ} {d : SimplexCategoryᵒᵖ} (i : Fin k) (v : Fin k → (Δ[1] : SSet.{0}).obj d) :
    Option (ICell k d) :=
  if h : IValid i v then some ⟨(i, v), h⟩ else none

theorem inorm_of {k : ℕ} {d : SimplexCategoryᵒᵖ} (p : ICell k d) : inorm p.1.1 p.1.2 = some p :=
  dif_pos p.2

theorem inorm_of_not {k : ℕ} {d : SimplexCategoryᵒᵖ} (i : Fin k)
    (v : Fin k → (Δ[1] : SSet.{0}).obj d) (h : ¬IValid i v) : inorm i v = none :=
  dif_neg h

def ilift {k k' : ℕ} {d d' : SimplexCategoryᵒᵖ} (F : Fin k → Fin k')
    (G : (Fin k → (Δ[1] : SSet.{0}).obj d) → Fin k' → (Δ[1] : SSet.{0}).obj d')
    (x : Option (ICell k d)) : Option (ICell k' d') :=
  x.bind fun p => inorm (F p.1.1) (G p.1.2)

theorem ilift_id {k : ℕ} {d : SimplexCategoryᵒᵖ} (x : Option (ICell k d)) :
    ilift id id x = x := by
  cases x with
  | none => rfl
  | some p => exact inorm_of p

theorem ilift_ilift {k k' k'' : ℕ} {d d' d'' : SimplexCategoryᵒᵖ} (F : Fin k → Fin k')
    (G : (Fin k → (Δ[1] : SSet.{0}).obj d) → Fin k' → (Δ[1] : SSet.{0}).obj d')
    (F' : Fin k' → Fin k'')
    (G' : (Fin k' → (Δ[1] : SSet.{0}).obj d') → Fin k'' → (Δ[1] : SSet.{0}).obj d'')
    (hG : ∀ p : ICell k d, IValid (F' (F p.1.1)) (G' (G p.1.2)) → IValid (F p.1.1) (G p.1.2))
    (x : Option (ICell k d)) : ilift F' G' (ilift F G x) = ilift (F' ∘ F) (G' ∘ G) x := by
  cases x with
  | none => rfl
  | some p =>
    show (inorm (F p.1.1) (G p.1.2)).bind _ = inorm (F' (F p.1.1)) (G' (G p.1.2))
    by_cases h : IValid (F p.1.1) (G p.1.2)
    · rw [inorm_of ⟨(F p.1.1, G p.1.2), h⟩]
      rfl
    · rw [inorm_of_not _ _ h, inorm_of_not _ _ fun h' => h (hG p h')]
      rfl

theorem ilift_congr {k k' : ℕ} {d d' : SimplexCategoryᵒᵖ} {F F' : Fin k → Fin k'}
    {G G' : (Fin k → (Δ[1] : SSet.{0}).obj d) → Fin k' → (Δ[1] : SSet.{0}).obj d'}
    (hF : ∀ i, F i = F' i) (hG : ∀ v i, G v i = G' v i) (x : Option (ICell k d)) :
    ilift F G x = ilift F' G' x := by
  obtain rfl : F = F' := funext hF
  obtain rfl : G = G' := funext fun v => funext (hG v)
  rfl

theorem valid_face {k : ℕ} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (p : ICell k d)
    (h : ∀ j, j ≠ p.1.1 → SSet.CubeInterior d' ((Δ[1] : SSet.{0}).map θ (p.1.2 j))) :
    IValid p.1.1 (fun j => (Δ[1] : SSet.{0}).map θ (p.1.2 j)) :=
  ⟨by simp only [p.2.1, c0_map], h⟩

theorem valid_perm {k : ℕ} {d : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin k)) (p : ICell k d) :
    IValid (γ p.1.1) (fun j => p.1.2 (γ.symm j)) :=
  ⟨by simp only [Equiv.symm_apply_apply, p.2.1], fun j hj => p.2.2 _ fun h => hj (by
    rw [← h, Equiv.apply_symm_apply])⟩

def ind (k : ℕ) : SPt where
  obj d := ⟨Option (ICell k d), none⟩
  map θ := ⟨ilift id fun v j => (Δ[1] : SSet.{0}).map θ (v j), rfl⟩
  map_id d := Pointed.Hom.ext (funext fun x => by
    change ilift id (fun v j => (Δ[1] : SSet.{0}).map (𝟙 d) (v j)) x = x
    simp only [Functor.map_id_apply]
    exact ilift_id x)
  map_comp f g := Pointed.Hom.ext (funext fun x => by
    change ilift id (fun v j => (Δ[1] : SSet.{0}).map (f ≫ g) (v j)) x =
      ilift id (fun v j => (Δ[1] : SSet.{0}).map g (v j))
        (ilift id (fun v j => (Δ[1] : SSet.{0}).map f (v j)) x)
    refine Eq.trans ?_ (ilift_ilift _ _ _ _ (fun p h => valid_face f p fun j hj =>
      interior_of_map g _ (h.2 j hj)) x).symm
    simp only [Functor.map_comp_apply]
    rfl)

def indPerm {k : ℕ} (γ : Equiv.Perm (Fin k)) : ind k ⟶ ind k where
  app d := ⟨ilift γ fun v j => v (γ.symm j), rfl⟩
  naturality d d' θ := Pointed.Hom.ext (funext fun x => by
    change ilift γ (fun v j => v (γ.symm j))
        (ilift id (fun v j => (Δ[1] : SSet.{0}).map θ (v j)) x) =
      ilift id (fun v j => (Δ[1] : SSet.{0}).map θ (v j)) (ilift γ (fun v j => v (γ.symm j)) x)
    refine (ilift_ilift _ _ _ _ (fun p h => valid_face θ p fun j hj => by
        simpa only [Equiv.symm_apply_apply] using h.2 (γ j) fun e => hj (γ.injective e)) x).trans
      (Eq.trans ?_ (ilift_ilift γ (fun v j => v (γ.symm j)) id
        (fun v j => (Δ[1] : SSet.{0}).map θ (v j)) (fun p _ => valid_perm γ p) x).symm)
    rfl)

theorem indPerm_comp {k : ℕ} (γ δ : Equiv.Perm (Fin k)) :
    indPerm δ ≫ indPerm γ = indPerm (γ * δ) :=
  NatTrans.ext (funext fun d => Pointed.Hom.ext (funext fun x => by
    change ilift γ (fun v j => v (γ.symm j)) (ilift δ (fun v j => v (δ.symm j)) x) =
      ilift (γ * δ) (fun v j => v ((γ * δ).symm j)) x
    exact ilift_ilift _ _ _ _ (fun p _ => valid_perm δ p) x))

theorem indPerm_one {k : ℕ} : indPerm (1 : Equiv.Perm (Fin k)) = 𝟙 _ :=
  NatTrans.ext (funext fun _ => Pointed.Hom.ext (funext fun x => ilift_id x))

def indAction (k : ℕ) : Equiv.Perm (Fin k) →* Aut (ind k) where
  toFun γ :=
    { hom := indPerm γ
      inv := indPerm γ⁻¹
      hom_inv_id := by rw [indPerm_comp, inv_mul_cancel, indPerm_one]
      inv_hom_id := by rw [indPerm_comp, mul_inv_cancel, indPerm_one] }
  map_one' := Iso.ext indPerm_one
  map_mul' γ δ := Iso.ext (indPerm_comp γ δ).symm

def indσ (k : ℕ) : (Δ[1] : SSet.{0}) ⟶ (ind k ⟶[SSet.{0}] ind (k + 1)) :=
  (Functor.functorHomEquiv (ind k) (ind (k + 1)) Δ[1]).symm
    { app := fun d t => ⟨fun x => ilift Fin.castSucc (fun v => Fin.snoc (α := fun _ => _) v t) x,
        rfl⟩
      naturality := fun {d e} g t => Pointed.Hom.ext (funext fun x => by
        change ilift Fin.castSucc (fun v => Fin.snoc (α := fun _ => _) v
            ((Δ[1] : SSet.{0}).map g t))
            (ilift id (fun v j => (Δ[1] : SSet.{0}).map g (v j)) x) =
          ilift id (fun v j => (Δ[1] : SSet.{0}).map g (v j))
            (ilift Fin.castSucc (fun v => Fin.snoc (α := fun _ => _) v t) x)
        refine (ilift_ilift _ _ _ _ (fun p h => valid_face g p fun j hj => by
            simpa only [Fin.snoc_castSucc] using
              h.2 j.castSucc fun e => hj (Fin.castSucc_injective _ e)) x).trans
          (Eq.trans ?_ (ilift_ilift Fin.castSucc (fun v => Fin.snoc (α := fun _ => _) v t) id
            (fun v j => (Δ[1] : SSet.{0}).map g (v j)) (fun p h =>
              ⟨by simpa only [Fin.snoc_castSucc] using p.2.1,
                fun j hj => interior_of_map g _ (h.2 j hj)⟩) x).symm)
        exact ilift_congr (fun _ => rfl) (fun v j => congrFun (Fin.comp_snoc
          (fun s => (Δ[1] : SSet.{0}).map g s) v t).symm j) x) }

theorem iter_indσ (k : ℕ) (e : SimplexCategoryᵒᵖ) : ∀ m (w : Fin m → (Δ[1] : SSet.{0}).obj e)
    (d : SimplexCategoryᵒᵖ) (f : e ⟶ d) (x : (ind k).obj d),
    ((iterStructureMap indσ k e m w : (ind k ⟶[SSet.{0}] ind (k + m)).obj e).app d f).toFun x =
      ilift (Fin.castAdd m) (fun v => Fin.append v fun i => (Δ[1] : SSet.{0}).map f (w i)) x := by
  intro m
  induction m with
  | zero =>
    intro w d f x
    exact ((ilift_congr (fun _ => rfl) (fun v i => Fin.append_left v _ i) x).trans
      (ilift_id x)).symm
  | succ m ih =>
    intro w d f x
    change ilift Fin.castSucc (fun v => Fin.snoc (α := fun _ => _) v
      ((Δ[1] : SSet.{0}).map f (w (Fin.last m))))
        (((iterStructureMap indσ k e m (Fin.init w) : (ind k ⟶[SSet.{0}] ind (k + m)).obj e).app
          d f).toFun x) = _
    refine (congrArg _ (ih (Fin.init w) d f x)).trans ?_
    have hv : ∀ p : ICell k d, IValid (Fin.castSucc (Fin.castAdd m p.1.1))
        (Fin.snoc (α := fun _ => _) (Fin.append p.1.2 fun i => (Δ[1] : SSet.{0}).map f
          (Fin.init w i)) ((Δ[1] : SSet.{0}).map f (w (Fin.last m)))) →
        IValid (Fin.castAdd m p.1.1)
          (Fin.append p.1.2 fun i => (Δ[1] : SSet.{0}).map f (Fin.init w i)) :=
      fun p h => ⟨by rw [Fin.append_left]; exact p.2.1, fun j hj => by
        simpa only [Fin.snoc_castSucc] using
          h.2 j.castSucc fun e => hj (Fin.castSucc_injective _ e)⟩
    refine (ilift_ilift _ _ _ _ hv x).trans (ilift_congr (fun _ => Fin.ext rfl) (fun v i => ?_) x)
    exact congrFun ((Fin.append_snoc v _ _).symm.trans (congrArg (Fin.append v)
      (Fin.snoc_init_self (α := fun _ => _) fun i => (Δ[1] : SSet.{0}).map f (w i)))) i

def indSpec : SymmetricSpectrum SPt where
  X := ind
  act := indAction
  σ := indσ
  σ_boundary n := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨t, ht⟩ => ?_)
    apply Functor.functorHom_ext
    intro d f
    refine Pointed.Hom.ext (funext fun x => ?_)
    cases x with
    | none => rfl
    | some p =>
      refine inorm_of_not _ _ fun h => ?_
      have h' := h.2 (Fin.last n) (Fin.castSucc_ne_last _).symm
      simp only [Fin.snoc_last] at h'
      exact h' ((∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).map f ht)
  equivariant n m γ τ k w := by
    apply Functor.functorHom_ext
    intro d f
    refine Pointed.Hom.ext (funext fun x => ?_)
    let B := Equiv.Perm.blockSum n m (γ, τ)
    let w' : Fin m → (Δ[1] : SSet.{0}).obj d := fun j => (Δ[1] : SSet.{0}).map f (w j)
    refine (iter_indσ n k m (fun i => w (τ.symm i)) d f
      (ilift γ (fun v j => v (γ.symm j)) x)).trans (Eq.trans ?_ (congrArg
        (ilift B fun v j => v (B.symm j)) (iter_indσ n k m w d f x)).symm)
    have hv : ∀ p : ICell n d, IValid (B (Fin.castAdd m p.1.1))
        (fun j => Fin.append p.1.2 w' (B.symm j)) → IValid (Fin.castAdd m p.1.1)
          (Fin.append p.1.2 w') :=
      fun p h => ⟨by rw [Fin.append_left]; exact p.2.1, fun j hj => by
        simpa only [Equiv.symm_apply_apply] using h.2 (B j) fun e => hj (B.injective e)⟩
    refine (ilift_ilift _ _ _ _ (fun p _ => valid_perm γ p) x).trans (Eq.trans
      (ilift_congr (fun i => (blockSum_castAdd γ τ i).symm) (fun v i => ?_) x)
      (ilift_ilift _ _ _ _ hv x).symm)
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · exact (Fin.append_left _ _ a).trans ((congrArg (Fin.append v w')
        (blockSum_symm_castAdd γ τ a)).trans (Fin.append_left v w' _)).symm
    · exact (Fin.append_right _ _ b).trans ((congrArg (Fin.append v w')
        (blockSum_symm_natAdd γ τ b)).trans (Fin.append_right v w' _)).symm

theorem perm_fun_eq {k : ℕ} {α : Type} (π : Equiv.Perm (Fin k)) (F G : Fin k → α)
    (h : ∀ j, F j = G (π j)) : (fun j => F (π.symm j)) = G :=
  funext fun j => (h _).trans (congrArg G (π.apply_symm_apply j))

def insC {n : ℕ} {d : SimplexCategoryᵒᵖ} (v : SSet.OpenCube.{0} n d) : ICell (n + 1) d :=
  ⟨(Fin.last n, Fin.snoc (α := fun _ => _) v.1 (c0 d)), by
    refine ⟨by simp only [Fin.snoc_last], fun j hj => ?_⟩
    obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.2 hj
    simpa only [Fin.snoc_castSucc] using v.2 m⟩

def insO {n k : ℕ} (h : n + 1 = k) {d : SimplexCategoryᵒᵖ} (x : Option (SSet.OpenCube.{0} n d)) :
    Option (ICell k d) :=
  match k, h with
  | _, rfl => x.map insC

theorem insC_map {n : ℕ} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (x : Option (SSet.OpenCube.{0} n d)) :
    (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map θ (v i)) x).map insC =
      ilift id (fun v j => (Δ[1] : SSet.{0}).map θ (v j)) (x.map insC) := by
  cases x with
  | none => rfl
  | some v =>
    change Option.map insC (SSet.OpenCube.normalize _) = inorm (Fin.last n) _
    have e : (fun j => (Δ[1] : SSet.{0}).map θ (Fin.snoc (α := fun _ => _) v.1 (c0 d) j)) =
        Fin.snoc (α := fun _ => _) (fun i => (Δ[1] : SSet.{0}).map θ (v.1 i)) (c0 d') :=
      (Fin.comp_snoc (fun s => (Δ[1] : SSet.{0}).map θ s) v.1 (c0 d)).trans
        (congrArg (Fin.snoc (α := fun _ => _) (fun i => (Δ[1] : SSet.{0}).map θ (v.1 i)))
          (c0_map θ))
    by_cases hv : ∀ i, SSet.CubeInterior d' ((Δ[1] : SSet.{0}).map θ (v.1 i))
    · rw [normalize_of ⟨_, hv⟩]
      exact (inorm_of (insC ⟨_, hv⟩)).symm.trans (congrArg (inorm (Fin.last n)) e).symm
    · rw [normalize_of_not _ hv, inorm_of_not]
      · rfl
      · exact fun h => hv fun i => by
          have h' : SSet.CubeInterior d' ((Δ[1] : SSet.{0}).map θ
              (Fin.snoc (α := fun _ => _) v.1 (c0 d) i.castSucc)) :=
            h.2 i.castSucc (Fin.castSucc_ne_last i)
          simpa only [Fin.snoc_castSucc] using h'

theorem insC_σ {n : ℕ} {d : SimplexCategoryᵒᵖ} (v : SSet.OpenCube.{0} n d)
    (t : (Δ[1] : SSet.{0}).obj d) :
    inorm (Fin.castSucc (Fin.last n))
        (Fin.snoc (α := fun _ => _) (Fin.snoc (α := fun _ => _) v.1 (c0 d)) t) =
      ilift (shufπ n 1) (fun u j => u ((shufπ n 1).symm j))
        ((SSet.OpenCube.normalize (Fin.snoc (α := fun _ => _) v.1 t)).map insC) := by
  by_cases ht : SSet.CubeInterior d t
  · have hw : ∀ i, SSet.CubeInterior d (Fin.snoc (α := fun _ => _) v.1 t i) := fun i => by
      refine Fin.lastCases ?_ (fun m => ?_) i
      · simpa only [Fin.snoc_last] using ht
      · simpa only [Fin.snoc_castSucc] using v.2 m
    rw [normalize_of ⟨_, hw⟩]
    have h1 : shufπ n 1 (Fin.last (n + 1)) = Fin.castSucc (Fin.last n) :=
      (congrArg (shufπ n 1) (Fin.ext (by simp) :
        Fin.last (n + 1) = Fin.natAdd n (0 : Fin 1).succ)).trans
        ((shufπ_natAdd_succ n 1 0).trans (Fin.ext (by simp)))
    have h2 : shufπ n 1 (Fin.castSucc (Fin.last n)) = Fin.last (n + 1) :=
      (congrArg (shufπ n 1) (Fin.ext (by simp) :
        Fin.castSucc (Fin.last n) = Fin.natAdd n (0 : Fin (1 + 1)))).trans
        (shufπ_natAdd_zero n 1)
    have h3 : ∀ m : Fin n, shufπ n 1 (Fin.castSucc (Fin.castSucc m)) =
        Fin.castSucc (Fin.castSucc m) := fun m =>
      (congrArg (shufπ n 1) (Fin.ext rfl :
        Fin.castSucc (Fin.castSucc m) = Fin.castAdd (1 + 1) m)).trans
        ((shufπ_castAdd n 1 m).trans (Fin.ext rfl))
    have e := perm_fun_eq (shufπ n 1)
      (Fin.snoc (α := fun _ => _) (Fin.snoc (α := fun _ => _) v.1 t) (c0 d))
      (Fin.snoc (α := fun _ => _) (Fin.snoc (α := fun _ => _) v.1 (c0 d)) t) fun j => by
        refine Fin.lastCases ?_ (fun j => ?_) j
        · rw [h1, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last]
        · refine Fin.lastCases ?_ (fun m => ?_) j
          · rw [h2, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last]
          · rw [h3, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    change _ = inorm (shufπ n 1 (Fin.last (n + 1))) _
    rw [h1]
    exact congrArg _ e.symm
  · rw [normalize_of_not _ fun h => ht (by simpa only [Fin.snoc_last] using h (Fin.last n))]
    refine inorm_of_not _ _ fun h => ht ?_
    simpa only [Fin.snoc_last] using h.2 (Fin.last (n + 1)) (Fin.castSucc_ne_last _).symm

theorem insC_perm {n : ℕ} {d : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin 1))
    (v : SSet.OpenCube.{0} n d) :
    inorm (Equiv.Perm.blockSum n 1 (γ, τ) (Fin.last n))
        (fun j => Fin.snoc (α := fun _ => _) v.1 (c0 d) ((Equiv.Perm.blockSum n 1 (γ, τ)).symm j)) =
      some (insC ⟨fun i => v.1 (γ.symm i), fun _ => v.2 _⟩) := by
  have hl : Fin.last n = Fin.natAdd n (0 : Fin 1) := Fin.ext (by simp)
  have h1 : Equiv.Perm.blockSum n 1 (γ, τ) (Fin.last n) = Fin.last n := by
    rw [hl, blockSum_natAdd, Subsingleton.elim (τ 0) 0]
  have e := perm_fun_eq (Equiv.Perm.blockSum n 1 (γ, τ)) (Fin.snoc (α := fun _ => _) v.1 (c0 d))
    (Fin.snoc (α := fun _ => _) (fun i => v.1 (γ.symm i)) (c0 d)) fun j => by
      refine Fin.lastCases ?_ (fun m => ?_) j
      · rw [h1, Fin.snoc_last, Fin.snoc_last]
      · have h2 : Equiv.Perm.blockSum n 1 (γ, τ) (Fin.castSucc m) = Fin.castSucc (γ m) :=
          blockSum_castAdd γ τ m
        rw [h2, Fin.snoc_castSucc, Fin.snoc_castSucc, Equiv.symm_apply_apply]
  rw [h1, e]
  exact inorm_of (insC ⟨fun i => v.1 (γ.symm i), fun _ => v.2 _⟩)

def indIncl (n k : ℕ) (h : n + 1 = k) : S01.V.right ⟶ (sph n ⟶[SSet.{0}] ind k) :=
  (Functor.functorHomEquiv (sph n) (ind k) S01.V.right).symm
    { app := fun d (l : Option (Unit × (𝟙_ SSet.{0}).obj d)) =>
        ⟨fun x => l.bind fun _ => insO h x, by cases l <;> subst h <;> rfl⟩
      naturality := fun θ l => Pointed.Hom.ext (funext fun x => by
        subst h
        cases l with
        | none => rfl
        | some q => exact insC_map θ x) }

def indPairing : RightTwistedPairing 1 sphereSpectrumSPt S01 indSpec where
  f := indIncl
  base n k h := by
    ext j u
    exact Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => rfl)
  equivariant n k h γ τ j l := by
    subst h
    rw [permCongr_rfl]
    refine Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => ?_)
    rcases l with _ | q
    · rfl
    rcases x with _ | v
    · rfl
    exact (congrArg (Option.map insC)
      (normalize_of ⟨fun i => v.1 (γ.symm i), fun _ => v.2 _⟩)).trans
      (insC_perm γ τ v).symm
  σ n j l t := by
    refine Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => ?_)
    rcases l with _ | q
    · rfl
    rcases x with _ | v
    · rfl
    exact insC_σ v ((Δ[1] : SSet.{0}).map f t)

def ecell {n : ℕ} {d : SimplexCategoryᵒᵖ} (α : Equiv.Perm (Fin (n + 1)))
    (w : SSet.OpenCube.{0} n d) : ICell (n + 1) d :=
  ⟨(α (Fin.last n), fun j => Fin.snoc (α := fun _ => _) w.1 (c0 d) (α.symm j)),
    valid_perm α (insC w)⟩

def cut {n : ℕ} {d : SimplexCategoryᵒᵖ} (p : ICell (n + 1) d) : SSet.OpenCube.{0} n d :=
  ⟨fun m => p.1.2 (Equiv.swap p.1.1 (Fin.last n) (Fin.castSucc m)), fun m => p.2.2 _ fun h =>
    Fin.castSucc_ne_last m (by rwa [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h)⟩

theorem cell_eq {n : ℕ} {d : SimplexCategoryᵒᵖ} (p : ICell (n + 1) d) :
    p = ecell (Equiv.swap p.1.1 (Fin.last n)) (cut p) := by
  have key : ∀ y, Fin.snoc (α := fun _ => _) (cut p).1 (c0 d) y =
      p.1.2 (Equiv.swap p.1.1 (Fin.last n) y) := fun y => by
    refine Fin.lastCases ?_ (fun m => ?_) y
    · rw [Fin.snoc_last, Equiv.swap_apply_right, p.2.1]
    · rw [Fin.snoc_castSucc]
      rfl
  refine Subtype.ext (Prod.ext (Equiv.swap_apply_right _ _).symm (funext fun j => ?_))
  change p.1.2 j = Fin.snoc (α := fun _ => _) (cut p).1 (c0 d)
    ((Equiv.swap p.1.1 (Fin.last n)).symm j)
  rw [Equiv.symm_swap, key, Equiv.swap_apply_self]

theorem exists_blockSum {n : ℕ} (μ : Equiv.Perm (Fin (n + 1))) (hμ : μ (Fin.last n) = Fin.last n) :
    ∃ ρ : Equiv.Perm (Fin n), Equiv.Perm.blockSum n 1 (ρ, 1) = μ := by
  let e : Option (Fin n) ≃ Option (Fin n) := finSuccEquivLast.symm.trans (μ.trans finSuccEquivLast)
  have key : ∀ m, Fin.castSucc (Equiv.removeNone e m) = μ (Fin.castSucc m) := fun m => by
    have hs : ∃ x', e (some m) = some x' := by
      rcases hx : e (some m) with _ | x'
      · exfalso
        have h1 : finSuccEquivLast (μ (Fin.castSucc m)) = finSuccEquivLast (μ (Fin.last n)) := by
          rw [hμ, finSuccEquivLast_last, ← finSuccEquivLast_symm_some]
          exact hx
        exact Fin.castSucc_ne_last m (μ.injective (finSuccEquivLast.injective h1))
      · exact ⟨x', rfl⟩
    have h2 := Equiv.removeNone_some e hs
    apply finSuccEquivLast.injective
    rw [finSuccEquivLast_castSucc, h2]
    change finSuccEquivLast (μ (finSuccEquivLast.symm (some m))) = _
    rw [finSuccEquivLast_symm_some]
  refine ⟨Equiv.removeNone e, Equiv.ext fun i => ?_⟩
  refine Fin.lastCases ?_ (fun m => ?_) i
  · have hl : Fin.last n = Fin.natAdd n (0 : Fin 1) := Fin.ext (by simp)
    rw [hμ, hl, blockSum_natAdd]
    rfl
  · exact (blockSum_castAdd _ _ m).trans (key m)

theorem act_mul_apply (Z : SymmetricSpectrum SPt) (k : ℕ) (a b : Equiv.Perm (Fin k))
    (d : SimplexCategoryᵒᵖ) (y : (Z.X k).obj d) :
    ((Z.act k (a * b)).hom.app d).toFun y =
      ((Z.act k a).hom.app d).toFun (((Z.act k b).hom.app d).toFun y) :=
  congrArg (fun e : Aut (Z.X k) => (e.hom.app d).toFun y) (map_mul (Z.act k) a b)

section IndUniversal

variable {Z : SymmetricSpectrum SPt} (β : RightTwistedPairing 1 sphereSpectrumSPt S01 Z)

def rv (n : ℕ) (d : SimplexCategoryᵒᵖ) (x : (sph n).obj d) : (Z.X (n + 1)).obj d :=
  ((levelHom (C := SPt) ((β.f n (n + 1) rfl).app d (oneR d))).app d (𝟙 d)).toFun x

theorem rv_face (n : ℕ) {j d : SimplexCategoryᵒᵖ} (f : j ⟶ d) (x : (sph n).obj d) :
    ((levelHom (C := SPt) ((β.f n (n + 1) rfl).app j (oneR j))).app d f).toFun x = rv β n d x := by
  have h1 := congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt d) (sph n) (Z.X (n + 1)) =>
    (e.app d (𝟙 d)).toFun x) (NatTrans.naturality_apply (β.f n (n + 1) rfl) f (oneR j))
  refine Eq.trans ?_ h1.symm
  change _ = ((levelHom (C := SPt) ((β.f n (n + 1) rfl).app j (oneR j))).app d (f ≫ 𝟙 d)).toFun x
  rw [Category.comp_id]

theorem rv_nat (n : ℕ) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (x : (sph n).obj d) :
    rv β n d' (((sph n).map θ).toFun x) = ((Z.X (n + 1)).map θ).toFun (rv β n d x) := by
  have h4 := congrArg (fun e => Pointed.Hom.toFun e x)
    ((levelHom (C := SPt) ((β.f n (n + 1) rfl).app d (oneR d))).naturality θ (𝟙 d))
  refine (rv_face β n θ _).symm.trans (Eq.trans ?_ h4)
  change _ = ((levelHom (C := SPt) ((β.f n (n + 1) rfl).app d (oneR d))).app d' (𝟙 d ≫ θ)).toFun
    (((sph n).map θ).toFun x)
  rw [Category.id_comp]

theorem rv_act (n : ℕ) (d : SimplexCategoryᵒᵖ) (γ : Equiv.Perm (Fin n)) (x : (sph n).obj d) :
    rv β n d (((sphAction n γ).hom.app d).toFun x) =
      ((Z.act (n + 1) (Equiv.Perm.blockSum n 1 (γ, 1))).hom.app d).toFun (rv β n d x) := by
  have h := congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt d) (sph n) (Z.X (n + 1)) =>
    (e.app d (𝟙 d)).toFun x) (β.equivariant n (n + 1) rfl γ 1 d (oneR d))
  rw [permCongr_rfl] at h
  exact h

theorem rv_σ (n : ℕ) {j d : SimplexCategoryᵒᵖ} (f : j ⟶ d) (t : (Δ[1] : SSet.{0}).obj j)
    (x : (sph n).obj d) :
    ((levelHom (C := SPt) ((Z.σ (n + 1)).app j t)).app d f).toFun (rv β n d x) =
      ((Z.act (n + 1 + 1) (shufπ n 1)).hom.app d).toFun (rv β (n + 1) d
        (((levelHom (C := SPt) ((sphereSpectrumSPt.σ n).app j t)).app d f).toFun x)) := by
  have h := congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt j) (sph n) (Z.X (n + 1 + 1)) =>
    (e.app d f).toFun x) (β.σ n j (oneR j) t)
  refine (congrArg ((levelHom (C := SPt) ((Z.σ (n + 1)).app j t)).app d f).toFun
    (rv_face β n f x).symm).trans (h.trans ?_)
  exact congrArg ((Z.act (n + 1 + 1) (shufπ n 1)).hom.app d).toFun (rv_face β (n + 1) f _)

def gI (k : ℕ) (d : SimplexCategoryᵒᵖ) (x : Option (ICell k d)) : (Z.X k).obj d :=
  match k, x with
  | 0, _ => ((Z.X 0).obj d).point
  | n + 1, none => ((Z.X (n + 1)).obj d).point
  | n + 1, some p => ((Z.act (n + 1) (Equiv.swap p.1.1 (Fin.last n))).hom.app d).toFun
      (rv β n d (some (cut p)))

theorem gI_ecell {n : ℕ} {d : SimplexCategoryᵒᵖ} (α : Equiv.Perm (Fin (n + 1)))
    (w : SSet.OpenCube.{0} n d) :
    gI β (n + 1) d (some (ecell α w)) =
      ((Z.act (n + 1) α).hom.app d).toFun (rv β n d (some w)) := by
  let s := Equiv.swap (α (Fin.last n)) (Fin.last n)
  obtain ⟨ρ, hρ⟩ := exists_blockSum (s * α) (by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left])
  have hc : (some (cut (ecell α w)) : (sph n).obj d) =
      ((sphAction n ρ).hom.app d).toFun (some w) := by
    change _ = SSet.OpenCube.normalize fun i => w.1 (ρ.symm i)
    rw [normalize_of ⟨fun i => w.1 (ρ.symm i), fun _ => w.2 _⟩]
    refine congrArg some (Subtype.ext (funext fun m => ?_))
    have e1 : α.symm (s (Fin.castSucc m)) = Fin.castSucc (ρ.symm m) := by
      rw [Equiv.symm_apply_eq]
      have e2 := congrArg (fun π : Equiv.Perm (Fin (n + 1)) => π (Fin.castSucc (ρ.symm m))) hρ
      simp only [Equiv.Perm.mul_apply] at e2
      have e3 : Equiv.Perm.blockSum n 1 (ρ, 1) (Fin.castSucc (ρ.symm m)) = Fin.castSucc m :=
        (blockSum_castAdd _ _ _).trans (congrArg Fin.castSucc (ρ.apply_symm_apply m))
      rw [e3] at e2
      rw [e2, Equiv.swap_apply_self]
    change Fin.snoc (α := fun _ => _) w.1 (c0 d) (α.symm (s (Fin.castSucc m))) = w.1 (ρ.symm m)
    rw [e1, Fin.snoc_castSucc]
  change ((Z.act (n + 1) s).hom.app d).toFun (rv β n d (some (cut (ecell α w)))) = _
  rw [hc]
  refine (congrArg ((Z.act (n + 1) s).hom.app d).toFun (rv_act β n d ρ (some w))).trans
    ((act_mul_apply Z (n + 1) s _ d _).symm.trans ?_)
  have e : s * Equiv.Perm.blockSum n 1 (ρ, 1) = α := by rw [hρ, Equiv.swap_mul_self_mul]
  exact congrArg (fun π => ((Z.act (n + 1) π).hom.app d).toFun (rv β n d (some w))) e

theorem gI_perm {n : ℕ} {d : SimplexCategoryᵒᵖ} (α : Equiv.Perm (Fin (n + 1)))
    (y : Option (SSet.OpenCube.{0} n d)) :
    gI β (n + 1) d (((indPerm α).app d).toFun (y.map insC)) =
      ((Z.act (n + 1) α).hom.app d).toFun (rv β n d y) := by
  cases y with
  | none =>
    exact (((Z.act (n + 1) α).hom.app d).map_point.symm.trans (congrArg _
      (((levelHom (C := SPt) ((β.f n (n + 1) rfl).app d (oneR d))).app d (𝟙 d)).map_point.symm)))
  | some w =>
    exact (congrArg (gI β (n + 1) d) (inorm_of (ecell α w))).trans (gI_ecell β α w)

theorem gI_act (k : ℕ) (d : SimplexCategoryᵒᵖ) (γ : Equiv.Perm (Fin k)) (x : Option (ICell k d)) :
    gI β k d (((indPerm γ).app d).toFun x) = ((Z.act k γ).hom.app d).toFun (gI β k d x) := by
  rcases x with _ | p
  · cases k <;> exact ((Z.act _ γ).hom.app d).map_point.symm
  cases k with
  | zero => exact p.1.1.elim0
  | succ n =>
    rw [cell_eq p]
    have h := congrArg (fun e : ind (n + 1) ⟶ ind (n + 1) => (e.app d).toFun
      ((some (cut p) : Option (SSet.OpenCube.{0} n d)).map insC))
      (indPerm_comp γ (Equiv.swap p.1.1 (Fin.last n)))
    refine (congrArg (gI β (n + 1) d)
      (congrArg ((indPerm γ).app d).toFun (inorm_of (ecell _ (cut p))).symm)).trans ?_
    refine (congrArg (gI β (n + 1) d) h).trans ((gI_perm β _ _).trans ?_)
    exact (act_mul_apply Z (n + 1) γ _ d _).trans (congrArg ((Z.act (n + 1) γ).hom.app d).toFun
      (gI_ecell β _ (cut p)).symm)

theorem gI_nat (k : ℕ) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (x : Option (ICell k d)) :
    gI β k d' (((ind k).map θ).toFun x) = ((Z.X k).map θ).toFun (gI β k d x) := by
  rcases x with _ | p
  · cases k <;> exact ((Z.X _).map θ).map_point.symm
  cases k with
  | zero => exact p.1.1.elim0
  | succ n =>
    rw [cell_eq p]
    set α := Equiv.swap p.1.1 (Fin.last n)
    have h1 := congrArg (fun e => Pointed.Hom.toFun e
      (some (insC (cut p)) : Option (ICell (n + 1) d))) ((indPerm α).naturality θ)
    have h2 : (((ind (n + 1)).map θ).toFun (some (insC (cut p)))) =
        (((sph n).map θ).toFun (some (cut p))).map insC :=
      (insC_map θ (some (cut p))).symm
    have h3 := congrArg (fun e => Pointed.Hom.toFun e (rv β n d (some (cut p))))
      ((Z.act (n + 1) α).hom.naturality θ)
    refine (congrArg (gI β (n + 1) d') (congrArg ((ind (n + 1)).map θ).toFun
      (inorm_of (ecell α (cut p))).symm)).trans ?_
    refine (congrArg (gI β (n + 1) d') h1.symm).trans ?_
    refine (congrArg (fun y => gI β (n + 1) d' (((indPerm α).app d').toFun y)) h2).trans ?_
    refine (gI_perm β α _).trans ?_
    refine (congrArg ((Z.act (n + 1) α).hom.app d').toFun (rv_nat β n θ (some (cut p)))).trans ?_
    exact h3.trans (congrArg ((Z.X (n + 1)).map θ).toFun (gI_ecell β α (cut p)).symm)

theorem gI_σ (k : ℕ) {j d : SimplexCategoryᵒᵖ} (f : j ⟶ d) (t : (Δ[1] : SSet.{0}).obj j)
    (x : Option (ICell k d)) :
    gI β (k + 1) d (((levelHom (C := SPt) ((indSpec.σ k).app j t)).app d f).toFun x) =
      ((levelHom (C := SPt) ((Z.σ k).app j t)).app d f).toFun (gI β k d x) := by
  rcases x with _ | p
  · cases k <;> exact (((levelHom (C := SPt) ((Z.σ _).app j t)).app d f).map_point).symm
  cases k with
  | zero => exact p.1.1.elim0
  | succ n =>
    rw [cell_eq p]
    set α := Equiv.swap p.1.1 (Fin.last n)
    set w := cut p
    let B := Equiv.Perm.blockSum (n + 1) 1 (α, 1)
    have he := congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt j) (ind (n + 1))
      (ind (n + 1 + 1)) => (e.app d f).toFun (some (insC w)))
      (indSpec.equivariant (n + 1) 1 α 1 j fun _ => t)
    have hz := congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt j) (Z.X (n + 1))
      (Z.X (n + 1 + 1)) => (e.app d f).toFun (rv β n d (some w)))
      (Z.equivariant (n + 1) 1 α 1 j fun _ => t)
    have hs := insC_σ w ((Δ[1] : SSet.{0}).map f t)
    have hc := congrArg (fun e : ind (n + 1 + 1) ⟶ ind (n + 1 + 1) => (e.app d).toFun
      ((SSet.OpenCube.normalize (Fin.snoc (α := fun _ => _) w.1
        ((Δ[1] : SSet.{0}).map f t))).map insC)) (indPerm_comp B (shufπ n 1))
    refine (congrArg (fun y => gI β (n + 1 + 1) d (((levelHom (C := SPt)
      ((indSpec.σ (n + 1)).app j t)).app d f).toFun y)) (inorm_of (ecell α w)).symm).trans ?_
    refine (congrArg (gI β (n + 1 + 1) d) he).trans ?_
    refine (congrArg (fun y => gI β (n + 1 + 1) d (((indPerm B).app d).toFun y)) hs).trans ?_
    refine (congrArg (gI β (n + 1 + 1) d) hc).trans ((gI_perm β (B * shufπ n 1) _).trans ?_)
    refine Eq.trans ?_ (congrArg ((levelHom (C := SPt) ((Z.σ (n + 1)).app j t)).app d f).toFun
      (gI_ecell β α w)).symm
    refine Eq.trans ?_ hz.symm
    refine (act_mul_apply Z _ B _ d _).trans ?_
    exact congrArg ((Z.act (n + 1 + 1) B).hom.app d).toFun (rv_σ β n f t (some w)).symm

def gH (k : ℕ) : ind k ⟶ Z.X k where
  app d := ⟨gI β k d, by cases k <;> rfl⟩
  naturality _ _ θ := Pointed.Hom.ext (funext fun x => gI_nat β k θ x)

def indLift : indSpec ⟶ Z where
  app := gH β
  act k γ := NatTrans.ext (funext fun d => Pointed.Hom.ext (funext fun x => gI_act β k d γ x))
  σ k := by
    ext j t
    change levelHom ((indSpec.σ k).app j t) ≫ (toLevel SPt j).map (gH β (k + 1)) =
      (toLevel SPt j).map (gH β k) ≫ levelHom ((Z.σ k).app j t)
    exact Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => gI_σ β k f t x)

theorem ind_fac (n k : ℕ) (h : n + 1 = k) (j : SimplexCategoryᵒᵖ) (l : S01.V.right.obj j) :
    levelHom (C := SPt) ((indPairing.f n k h).app j l) ≫
        (toLevel SPt j).map (Hom.app (indLift β) k) =
      levelHom (C := SPt) ((β.f n k h).app j l) := by
  subst h
  refine Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => ?_)
  rcases l with _ | q
  · exact (congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt j) (sph n) (Z.X (n + 1)) =>
      (e.app d f).toFun x) (ConcreteCategory.congr_hom
        (NatTrans.congr_app (β.base n (n + 1) rfl) j) PUnit.unit)).symm
  rcases x with _ | w
  · exact ((levelHom (C := SPt) ((β.f n (n + 1) rfl).app j (some q))).app d f).map_point.symm
  have h1 : ((Z.act (n + 1) 1).hom.app d).toFun (rv β n d (some w)) = rv β n d (some w) := by
    rw [map_one]
    rfl
  exact ((gI_ecell β 1 w).trans h1).trans (rv_face β n f (some w)).symm

end IndUniversal

def indSmash : RightTwistedSmash 1 sphereSpectrumSPt S01 where
  pt := indSpec
  ι := indPairing
  universal Z β := by
    refine ⟨indLift β, fun n k h j l => ind_fac β n k h j l, fun g' hg => hom_ext_of_app fun k =>
      NatTrans.ext (funext fun d => Pointed.Hom.ext (funext fun x => ?_))⟩
    rcases x with _ | p
    · exact ((Hom.app g' k).app d).map_point.trans ((Hom.app (indLift β) k).app d).map_point.symm
    cases k with
    | zero => exact p.1.1.elim0
    | succ n =>
      rw [cell_eq p]
      set α := Equiv.swap p.1.1 (Fin.last n)
      set w := cut p
      have h3 := congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt d) (sph n) (Z.X (n + 1)) =>
        (e.app d (𝟙 d)).toFun (some w)) (hg n (n + 1) rfl d (oneR d))
      have ha := congrArg (fun e => Pointed.Hom.toFun (e.app d) (some (insC w)))
        (Hom.act g' (n + 1) α)
      refine (congrArg ((Hom.app g' (n + 1)).app d).toFun (inorm_of (ecell α w)).symm).trans ?_
      refine ha.trans ?_
      refine (congrArg ((Z.act (n + 1) α).hom.app d).toFun h3).trans ?_
      exact (gI_ecell β α w).symm

end Induction


section LeftInduction

theorem fst_valid_iff {n : ℕ} {d : SimplexCategoryᵒᵖ} (v : Fin n → (Δ[1] : SSet.{0}).obj d) :
    IValid (Fin.castAdd n (0 : Fin 1)) (Fin.append (fun _ : Fin 1 => c0 d) v) ↔
      ∀ i, SSet.CubeInterior d (v i) := by
  constructor
  · intro h i
    have h' := h.2 (Fin.natAdd 1 i) fun e => absurd (congrArg Fin.val e) (by simp)
    rwa [Fin.append_right] at h'
  · intro h
    refine ⟨Fin.append_left _ _ 0, fun j hj => ?_⟩
    refine Fin.addCases (motive := fun j => j ≠ Fin.castAdd n (0 : Fin 1) →
      SSet.CubeInterior d (Fin.append (fun _ : Fin 1 => c0 d) v j)) (fun a ha => ?_)
      (fun b _ => ?_) j hj
    · exact absurd (congrArg (Fin.castAdd n) (Subsingleton.elim a 0)) ha
    · rw [Fin.append_right]
      exact h b

def fstC {n : ℕ} {d : SimplexCategoryᵒᵖ} (w : SSet.OpenCube.{0} n d) : ICell (1 + n) d :=
  ⟨(Fin.castAdd n 0, Fin.append (fun _ : Fin 1 => c0 d) w.1), (fst_valid_iff w.1).2 w.2⟩

theorem fst_inorm {n : ℕ} {d : SimplexCategoryᵒᵖ} (v : Fin n → (Δ[1] : SSet.{0}).obj d) :
    inorm (Fin.castAdd n (0 : Fin 1)) (Fin.append (fun _ : Fin 1 => c0 d) v) =
      (SSet.OpenCube.normalize v).map fstC := by
  by_cases hv : ∀ i, SSet.CubeInterior d (v i)
  · rw [normalize_of ⟨v, hv⟩]
    exact inorm_of (fstC ⟨v, hv⟩)
  · rw [normalize_of_not _ hv]
    exact inorm_of_not _ _ fun h => hv ((fst_valid_iff v).1 h)

theorem fstC_map {n : ℕ} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (x : Option (SSet.OpenCube.{0} n d)) :
    (SSet.OpenCube.lift (fun v i => (Δ[1] : SSet.{0}).map θ (v i)) x).map fstC =
      ilift id (fun v j => (Δ[1] : SSet.{0}).map θ (v j)) (x.map fstC) := by
  cases x with
  | none => rfl
  | some w =>
    change _ = inorm (Fin.castAdd n 0) fun j =>
      (Δ[1] : SSet.{0}).map θ (Fin.append (fun _ : Fin 1 => c0 d) w.1 j)
    have e : (fun j => (Δ[1] : SSet.{0}).map θ (Fin.append (fun _ : Fin 1 => c0 d) w.1 j)) =
        Fin.append (fun _ : Fin 1 => c0 d') fun i => (Δ[1] : SSet.{0}).map θ (w.1 i) := by
      funext j
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · rw [Fin.append_left, Fin.append_left, c0_map]
      · rw [Fin.append_right, Fin.append_right]
    rw [e, fst_inorm]
    rfl

def fstIncl (n : ℕ) : sphA.X n ⟶ (sph0 ⟶[SSet.{0}] ind (1 + n)) :=
  (Functor.functorHomEquiv sph0 (ind (1 + n)) (sphA.X n)).symm
    { app := fun d (a : Option (SSet.OpenCube.{0} n d)) =>
        ⟨fun (x : Option (Unit × (𝟙_ SSet.{0}).obj d)) => x.bind fun _ => a.map fstC, rfl⟩
      naturality := fun {d d'} θ a => Pointed.Hom.ext (funext fun x => by
        cases x with
        | none => rfl
        | some c => exact fstC_map θ a) }

def leftIndPairing : LeftTwistedPairing 1 S0C1 sphA indSpec where
  f := fstIncl
  base n := by
    ext j u
    exact Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => by cases x <;> rfl)
  equivariant n γ τ j a := by
    refine Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => ?_)
    rcases x with _ | q
    · rfl
    let B := Equiv.Perm.blockSum 1 n (γ, τ)
    change ((sphA.X n).map f ((sphA.act n τ).hom.app j a)).map fstC =
      ilift B (fun v j => v (B.symm j)) (((sphA.X n).map f a).map fstC)
    rw [← NatTrans.naturality_apply (sphA.act n τ).hom f a]
    generalize (sphA.X n).map f a = b
    rcases b with _ | w
    · rfl
    change (SSet.OpenCube.normalize fun i => w.1 (τ.symm i)).map fstC =
      inorm (B (Fin.castAdd n 0)) fun j => Fin.append (fun _ : Fin 1 => c0 d) w.1 (B.symm j)
    have h1 : B (Fin.castAdd n 0) = Fin.castAdd n 0 := by
      rw [blockSum_castAdd, Subsingleton.elim (γ 0) 0]
    have e : (fun j => Fin.append (fun _ : Fin 1 => c0 d) w.1 (B.symm j)) =
        Fin.append (fun _ : Fin 1 => c0 d) fun i => w.1 (τ.symm i) := by
      funext j
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · rw [blockSum_symm_castAdd, Fin.append_left, Fin.append_left]
      · rw [blockSum_symm_natAdd, Fin.append_right, Fin.append_right]
    rw [h1, e, fst_inorm]
  σ n j a t := by
    refine Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => ?_)
    rcases x with _ | q
    · rfl
    change ((sphA.X (n + 1)).map f ((sphA.σ n).app j ⟨a, t⟩)).map fstC =
      ilift Fin.castSucc (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map f t))
        (((sphA.X n).map f a).map fstC)
    rw [← NatTrans.naturality_apply (sphA.σ n) f ⟨a, t⟩]
    change ((sphA.σ n).app d ⟨(sphA.X n).map f a, (Δ[1] : SSet.{0}).map f t⟩).map fstC = _
    generalize (sphA.X n).map f a = b
    generalize (Δ[1] : SSet.{0}).map f t = s
    rcases b with _ | w
    · rfl
    change (SSet.OpenCube.normalize (Fin.snoc (α := fun _ => _) w.1 s)).map fstC =
      inorm (Fin.castSucc (Fin.castAdd n 0))
        (Fin.snoc (α := fun _ => _) (Fin.append (fun _ : Fin 1 => c0 d) w.1) s)
    rw [← Fin.append_snoc, show (Fin.castSucc (Fin.castAdd n (0 : Fin 1)) : Fin (1 + n + 1)) =
      Fin.castAdd (n + 1) 0 from Fin.ext rfl, fst_inorm]

abbrev cyc (n : ℕ) : Equiv.Perm (Fin (n + 1)) := (finRotate (n + 1)).symm

theorem cyc_zero (n : ℕ) : cyc n 0 = Fin.last n := by
  rw [Equiv.symm_apply_eq, finRotate_last]

theorem cyc_succ {n : ℕ} (i : Fin n) : cyc n i.succ = i.castSucc := by
  rw [Equiv.symm_apply_eq]
  refine Fin.ext ?_
  rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last i)]
  simp

theorem shufπ_last (n : ℕ) : shufπ n 1 (Fin.last (n + 1)) = Fin.castSucc (Fin.last n) :=
  (congrArg (shufπ n 1) (Fin.ext (by simp) :
    Fin.last (n + 1) = Fin.natAdd n (0 : Fin 1).succ)).trans
    ((shufπ_natAdd_succ n 1 0).trans (Fin.ext (by simp)))

theorem shufπ_castSucc_last (n : ℕ) :
    shufπ n 1 (Fin.castSucc (Fin.last n)) = Fin.last (n + 1) :=
  (congrArg (shufπ n 1) (Fin.ext (by simp) :
    Fin.castSucc (Fin.last n) = Fin.natAdd n (0 : Fin (1 + 1)))).trans
    (shufπ_natAdd_zero n 1)

theorem shufπ_castSucc_castSucc {n : ℕ} (m : Fin n) :
    shufπ n 1 (Fin.castSucc (Fin.castSucc m)) = Fin.castSucc (Fin.castSucc m) :=
  (congrArg (shufπ n 1) (Fin.ext rfl :
    Fin.castSucc (Fin.castSucc m) = Fin.castAdd (1 + 1) m)).trans
    ((shufπ_castAdd n 1 m).trans (Fin.ext rfl))

theorem cyc_mul_blockSum {n : ℕ} (γ : Equiv.Perm (Fin n)) :
    cyc n * (finCongr (Nat.add_comm 1 n)).permCongr (Equiv.Perm.blockSum 1 n (1, γ)) =
      Equiv.Perm.blockSum n 1 (γ, 1) * cyc n := by
  refine Equiv.ext fun i => ?_
  simp only [Equiv.Perm.mul_apply, Equiv.permCongr_apply, finCongr_symm, finCongr_apply]
  refine Fin.cases ?_ (fun k => ?_) i
  · have h0 : Fin.cast (Nat.add_comm 1 n).symm (0 : Fin (n + 1)) = Fin.castAdd n 0 := Fin.ext rfl
    have hl : Fin.last n = Fin.natAdd n (0 : Fin 1) := Fin.ext (by simp)
    rw [h0, blockSum_castAdd, cyc_zero, hl, blockSum_natAdd]
    exact congrArg (cyc n) (Fin.ext rfl) |>.trans (cyc_zero n) |>.trans (Fin.ext (by simp))
  · have h1 : Fin.cast (Nat.add_comm 1 n).symm k.succ = Fin.natAdd 1 k :=
      Fin.ext (by simp [Nat.add_comm])
    have h2 : Fin.cast (Nat.add_comm 1 n) (Fin.natAdd 1 (γ k)) = (γ k).succ :=
      Fin.ext (by simp [Nat.add_comm])
    rw [h1, blockSum_natAdd, h2, cyc_succ, cyc_succ]
    exact (blockSum_castAdd γ 1 k).symm

theorem blockSum_cyc (n : ℕ) :
    Equiv.Perm.blockSum (n + 1) 1 (cyc n, 1) = shufπ n 1 * cyc (n + 1) := by
  refine Equiv.ext fun i => ?_
  rw [Equiv.Perm.mul_apply]
  refine Fin.cases ?_ (fun k => ?_) i
  · have h0 : (0 : Fin (n + 1 + 1)) = Fin.castAdd 1 (0 : Fin (n + 1)) := Fin.ext rfl
    rw [h0, blockSum_castAdd, cyc_zero, ← h0, cyc_zero, shufπ_last]
    rfl
  · rw [cyc_succ]
    refine Fin.lastCases ?_ (fun m => ?_) k
    · have hl : (Fin.last n).succ = Fin.natAdd (n + 1) (0 : Fin 1) := Fin.ext (by simp)
      rw [hl, blockSum_natAdd, shufπ_castSucc_last]
      exact Fin.ext (by simp)
    · have hs : (Fin.castSucc m).succ = Fin.castAdd 1 m.succ := Fin.ext rfl
      rw [hs, blockSum_castAdd, cyc_succ, shufπ_castSucc_castSucc]
      rfl

abbrev trZ (Z : SymmetricSpectrum SPt) (n : ℕ) : Z.X (1 + n) ⟶ Z.X (n + 1) :=
  eqToHom (congrArg Z.X (Nat.add_comm 1 n))

theorem tr_act_apply (Z : SymmetricSpectrum SPt) {a b : ℕ} (e : a = b) (π : Equiv.Perm (Fin a))
    (d : SimplexCategoryᵒᵖ) (y : (Z.X a).obj d) :
    ((eqToHom (congrArg Z.X e)).app d).toFun (((Z.act a π).hom.app d).toFun y) =
      ((Z.act b ((finCongr e).permCongr π)).hom.app d).toFun
        (((eqToHom (congrArg Z.X e)).app d).toFun y) := by
  subst e
  rw [permCongr_rfl]
  rfl

theorem tr_σ_apply (Z : SymmetricSpectrum SPt) {a b : ℕ} (e : a = b) {j d : SimplexCategoryᵒᵖ}
    (f : j ⟶ d) (t : (Δ[1] : SSet.{0}).obj j) (y : (Z.X a).obj d) :
    ((levelHom (C := SPt) ((Z.σ b).app j t)).app d f).toFun
        (((eqToHom (congrArg Z.X e)).app d).toFun y) =
      ((eqToHom (congrArg Z.X (congrArg (· + 1) e))).app d).toFun
        (((levelHom (C := SPt) ((Z.σ a).app j t)).app d f).toFun y) := by
  subst e
  rfl

theorem hom_tr_apply {A B : SymmetricSpectrum SPt} (g : A ⟶ B) {a b : ℕ} (e : a = b)
    (d : SimplexCategoryᵒᵖ) (y : (A.X a).obj d) :
    ((Hom.app g b).app d).toFun (((eqToHom (congrArg A.X e)).app d).toFun y) =
      ((eqToHom (congrArg B.X e)).app d).toFun (((Hom.app g a).app d).toFun y) := by
  subst e
  rfl

theorem σ_face (Z : SymmetricSpectrum SPt) (k : ℕ) {j d : SimplexCategoryᵒᵖ} (f : j ⟶ d)
    (t : (Δ[1] : SSet.{0}).obj j) (y : (Z.X k).obj d) :
    ((levelHom (C := SPt) ((Z.σ k).app j t)).app d f).toFun y =
      ((levelHom (C := SPt) ((Z.σ k).app d ((Δ[1] : SSet.{0}).map f t))).app d (𝟙 d)).toFun y := by
  rw [NatTrans.naturality_apply (Z.σ k) f t]
  change _ = ((levelHom (C := SPt) ((Z.σ k).app j t)).app d (f ≫ 𝟙 d)).toFun _
  rw [Category.comp_id]

theorem σ_act_apply (Z : SymmetricSpectrum SPt) (k : ℕ) (α : Equiv.Perm (Fin k))
    {j d : SimplexCategoryᵒᵖ} (f : j ⟶ d) (t : (Δ[1] : SSet.{0}).obj j) (y : (Z.X k).obj d) :
    ((levelHom (C := SPt) ((Z.σ k).app j t)).app d f).toFun (((Z.act k α).hom.app d).toFun y) =
      ((Z.act (k + 1) (Equiv.Perm.blockSum k 1 (α, 1))).hom.app d).toFun
        (((levelHom (C := SPt) ((Z.σ k).app j t)).app d f).toFun y) :=
  congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt j) (Z.X k) (Z.X (k + 1)) =>
    (e.app d f).toFun y) (Z.equivariant k 1 α 1 j fun _ => t)

section LeftUniversalInd

variable {Z : SymmetricSpectrum SPt} (β : LeftTwistedPairing 1 S0C1 sphA Z)

def lv (n : ℕ) (d : SimplexCategoryᵒᵖ) (a : (sphA.X n).obj d) : (Z.X (1 + n)).obj d :=
  ((levelHom (C := SPt) ((β.f n).app d a)).app d (𝟙 d)).toFun (one0 d)

theorem lv_face (n : ℕ) {j d : SimplexCategoryᵒᵖ} (f : j ⟶ d) (a : (sphA.X n).obj j) :
    ((levelHom (C := SPt) ((β.f n).app j a)).app d f).toFun (one0 d) =
      lv β n d ((sphA.X n).map f a) := by
  have h1 := NatTrans.naturality_apply (β.f n) f a
  unfold lv
  rw [h1]
  change _ = ((levelHom (C := SPt) ((β.f n).app j a)).app d (f ≫ 𝟙 d)).toFun _
  rw [Category.comp_id]

theorem lv_nat (n : ℕ) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (a : (sphA.X n).obj d) :
    lv β n d' ((sphA.X n).map θ a) = ((Z.X (1 + n)).map θ).toFun (lv β n d a) := by
  have h4 := congrArg (fun e => Pointed.Hom.toFun e (one0 d))
    ((levelHom (C := SPt) ((β.f n).app d a)).naturality θ (𝟙 d))
  refine (lv_face β n θ a).symm.trans (Eq.trans ?_ h4)
  change _ = ((levelHom (C := SPt) ((β.f n).app d a)).app d' (𝟙 d ≫ θ)).toFun (one0 d')
  rw [Category.id_comp]

theorem lv_none (n : ℕ) (d : SimplexCategoryᵒᵖ) :
    lv β n d (none : Option (SSet.OpenCube.{0} n d)) = ((Z.X (1 + n)).obj d).point :=
  congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt d) S0C1.V (Z.X (1 + n)) =>
    (e.app d (𝟙 d)).toFun (one0 d))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (β.base n) d) PUnit.unit)

theorem lv_act (n : ℕ) (d : SimplexCategoryᵒᵖ) (τ : Equiv.Perm (Fin n)) (a : (sphA.X n).obj d) :
    lv β n d ((sphA.act n τ).hom.app d a) =
      ((Z.act (1 + n) (Equiv.Perm.blockSum 1 n (1, τ))).hom.app d).toFun (lv β n d a) :=
  congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt d) S0C1.V (Z.X (1 + n)) =>
    (e.app d (𝟙 d)).toFun (one0 d)) (β.equivariant n 1 τ d a)

theorem lv_σ (n : ℕ) (d : SimplexCategoryᵒᵖ) (a : (sphA.X n).obj d)
    (t : (Δ[1] : SSet.{0}).obj d) :
    lv β (n + 1) d ((sphA.σ n).app d ⟨a, t⟩) =
      ((levelHom (C := SPt) ((Z.σ (1 + n)).app d t)).app d (𝟙 d)).toFun (lv β n d a) :=
  congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt d) S0C1.V (Z.X (1 + n + 1)) =>
    (e.app d (𝟙 d)).toFun (one0 d)) (β.σ n d a t)

def rAt (n : ℕ) (d : SimplexCategoryᵒᵖ) (x : (sph n).obj d) : (Z.X (n + 1)).obj d :=
  ((Z.act (n + 1) (cyc n)).hom.app d).toFun (((trZ Z n).app d).toFun (lv β n d x))

theorem rAt_none (n : ℕ) (d : SimplexCategoryᵒᵖ) :
    rAt β n d (none : Option (SSet.OpenCube.{0} n d)) = ((Z.X (n + 1)).obj d).point := by
  unfold rAt
  rw [lv_none, ((trZ Z n).app d).map_point, ((Z.act (n + 1) (cyc n)).hom.app d).map_point]

theorem rAt_nat (n : ℕ) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (x : (sph n).obj d) :
    rAt β n d' (((sph n).map θ).toFun x) = ((Z.X (n + 1)).map θ).toFun (rAt β n d x) := by
  have h1 := congrArg (fun e => Pointed.Hom.toFun e (lv β n d x)) ((trZ Z n).naturality θ)
  have h2 := congrArg (fun e => Pointed.Hom.toFun e (((trZ Z n).app d).toFun (lv β n d x)))
    ((Z.act (n + 1) (cyc n)).hom.naturality θ)
  unfold rAt
  refine (congrArg (fun y => ((Z.act (n + 1) (cyc n)).hom.app d').toFun
    (((trZ Z n).app d').toFun y)) (lv_nat β n θ x)).trans ?_
  exact (congrArg ((Z.act (n + 1) (cyc n)).hom.app d').toFun h1).trans h2

theorem rAt_act (n : ℕ) (d : SimplexCategoryᵒᵖ) (γ : Equiv.Perm (Fin n)) (x : (sph n).obj d) :
    rAt β n d (((sphAction n γ).hom.app d).toFun x) =
      ((Z.act (n + 1) (Equiv.Perm.blockSum n 1 (γ, 1))).hom.app d).toFun (rAt β n d x) := by
  unfold rAt
  refine (congrArg (fun y => ((Z.act (n + 1) (cyc n)).hom.app d).toFun
    (((trZ Z n).app d).toFun y)) (lv_act β n d γ x)).trans ?_
  rw [tr_act_apply Z (Nat.add_comm 1 n), ← act_mul_apply, ← act_mul_apply, cyc_mul_blockSum]

theorem rAt_σ (n : ℕ) {j d : SimplexCategoryᵒᵖ} (f : j ⟶ d) (t : (Δ[1] : SSet.{0}).obj j)
    (x : (sph n).obj d) :
    ((levelHom (C := SPt) ((Z.σ (n + 1)).app j t)).app d f).toFun (rAt β n d x) =
      ((Z.act (n + 1 + 1) (shufπ n 1)).hom.app d).toFun (rAt β (n + 1) d
        (((levelHom (C := SPt) ((sphereSpectrumSPt.σ n).app j t)).app d f).toFun x)) := by
  let y := lv β (n + 1) d ((sphA.σ n).app d ⟨x, (Δ[1] : SSet.{0}).map f t⟩)
  refine (σ_act_apply Z (n + 1) (cyc n) f t _).trans ?_
  refine (congrArg ((Z.act (n + 1 + 1) (Equiv.Perm.blockSum (n + 1) 1 (cyc n, 1))).hom.app d).toFun
    ((tr_σ_apply Z (Nat.add_comm 1 n) f t _).trans (congrArg _
      ((σ_face Z (1 + n) f t _).trans (lv_σ β n d x _).symm)))).trans ?_
  refine Eq.trans ?_ (act_mul_apply Z _ _ _ d (((trZ Z (n + 1)).app d).toFun y))
  exact congrArg (fun π => ((Z.act (n + 1 + 1) π).hom.app d).toFun
    (((trZ Z (n + 1)).app d).toFun y)) (blockSum_cyc n)

def rightOf' (n : ℕ) : S01.V.right ⟶ (sph n ⟶[SSet.{0}] Z.X (n + 1)) :=
  (Functor.functorHomEquiv (sph n) (Z.X (n + 1)) S01.V.right).symm
    { app := fun d (l : Option (Unit × (𝟙_ SSet.{0}).obj d)) =>
        ⟨fun x => Option.elim l ((Z.X (n + 1)).obj d).point fun _ => rAt β n d x, by
          cases l with
          | none => rfl
          | some _ => exact rAt_none β n d⟩
      naturality := fun θ l => Pointed.Hom.ext (funext fun x => by
        cases l with
        | none => exact ((Z.X (n + 1)).map θ).map_point.symm
        | some _ => exact rAt_nat β n θ x) }

def rightOf (n k : ℕ) (h : n + 1 = k) : S01.V.right ⟶ (sph n ⟶[SSet.{0}] Z.X k) :=
  match k, h with
  | _, rfl => rightOf' β n

def rightPairingOf : RightTwistedPairing 1 sphereSpectrumSPt S01 Z where
  f := rightOf β
  base n k h := by
    subst h
    ext j u
    exact Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => rfl)
  equivariant n k h γ τ j l := by
    subst h
    rw [permCongr_rfl, Subsingleton.elim τ 1]
    refine Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => ?_)
    rcases l with _ | q
    · exact ((Z.act (n + 1) (Equiv.Perm.blockSum n 1 (γ, 1))).hom.app d).map_point.symm
    exact rAt_act β n d γ x
  σ n j l t := by
    refine Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => ?_)
    rcases l with _ | q
    · exact (((levelHom (C := SPt) ((Z.σ (n + 1)).app j t)).app d f).map_point).trans
        ((Z.act (n + 1 + 1) (shufπ n 1)).hom.app d).map_point.symm
    exact rAt_σ β n f t x

end LeftUniversalInd

def castCell {a b : ℕ} (e : a = b) {d : SimplexCategoryᵒᵖ} (p : ICell a d) : ICell b d :=
  ⟨(Fin.cast e p.1.1, fun j => p.1.2 (Fin.cast e.symm j)), by subst e; exact p.2⟩

theorem indTr_apply {a b : ℕ} (e : a = b) (d : SimplexCategoryᵒᵖ) (x : Option (ICell a d)) :
    ((eqToHom (congrArg indSpec.X e)).app d).toFun x = x.map (castCell e) := by
  subst e
  cases x <;> rfl

theorem cyc_indTr {n : ℕ} (d : SimplexCategoryᵒᵖ) (y : Option (SSet.OpenCube.{0} n d)) :
    ((indPerm (cyc n)).app d).toFun
        (((eqToHom (congrArg indSpec.X (Nat.add_comm 1 n))).app d).toFun (y.map fstC)) =
      y.map insC := by
  rw [indTr_apply]
  rcases y with _ | w
  · rfl
  show ilift (cyc n) (fun v j => v ((cyc n).symm j))
    (some (castCell (Nat.add_comm 1 n) (fstC w))) = some (insC w)
  change inorm (cyc n (Fin.cast (Nat.add_comm 1 n) (Fin.castAdd n 0))) (fun j =>
    Fin.append (fun _ : Fin 1 => c0 d) w.1 (Fin.cast (Nat.add_comm 1 n).symm ((cyc n).symm j))) =
      some (insC w)
  have h0 : Fin.cast (Nat.add_comm 1 n) (Fin.castAdd n (0 : Fin 1)) = 0 := Fin.ext rfl
  have e : (fun j => Fin.append (fun _ : Fin 1 => c0 d) w.1
      (Fin.cast (Nat.add_comm 1 n).symm ((cyc n).symm j))) =
      Fin.snoc (α := fun _ => _) w.1 (c0 d) := by
    funext j
    rw [Equiv.symm_symm]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [finRotate_last, Fin.snoc_last]
      exact (congrArg (Fin.append (fun _ : Fin 1 => c0 d) w.1)
        (Fin.ext rfl : Fin.cast (Nat.add_comm 1 n).symm 0 = Fin.castAdd n 0)).trans
        (Fin.append_left _ _ 0)
    · have hi : Fin.cast (Nat.add_comm 1 n).symm (finRotate (n + 1) (Fin.castSucc i)) =
          Fin.natAdd 1 i := Fin.ext (by
        rw [Fin.val_cast, coe_finRotate_of_ne_last (Fin.castSucc_ne_last i)]
        simp [Nat.add_comm])
      rw [hi, Fin.append_right, Fin.snoc_castSucc]
  rw [h0, cyc_zero, e]
  exact inorm_of (insC w)

theorem hom_insC {Z : SymmetricSpectrum SPt} (g : indSpec ⟶ Z) (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (y : Option (SSet.OpenCube.{0} n d)) :
    ((Hom.app g (n + 1)).app d).toFun (y.map insC) =
      ((Z.act (n + 1) (cyc n)).hom.app d).toFun
        (((trZ Z n).app d).toFun (((Hom.app g (1 + n)).app d).toFun (y.map fstC))) := by
  let z := ((eqToHom (congrArg indSpec.X (Nat.add_comm 1 n))).app d).toFun (y.map fstC)
  have ha := congrArg (fun e => Pointed.Hom.toFun (e.app d) z) (Hom.act g (n + 1) (cyc n))
  refine (congrArg ((Hom.app g (n + 1)).app d).toFun (cyc_indTr d y).symm).trans (ha.trans ?_)
  exact congrArg ((Z.act (n + 1) (cyc n)).hom.app d).toFun
    (hom_tr_apply g (Nat.add_comm 1 n) d (y.map fstC))

theorem iso_app_injective {A B : SPt} (e : A ≅ B) (d : SimplexCategoryᵒᵖ) :
    Function.Injective (e.hom.app d).toFun := fun y y' h => by
  have k : ∀ z, (e.inv.app d).toFun ((e.hom.app d).toFun z) = z := fun z =>
    congrArg (fun φ : A ⟶ A => (φ.app d).toFun z) e.hom_inv_id
  rw [← k y, ← k y', h]

section LeftUniversalInd

variable {Z : SymmetricSpectrum SPt} (β : LeftTwistedPairing 1 S0C1 sphA Z)

theorem left_eval_lift (n : ℕ) (d : SimplexCategoryᵒᵖ) (y : Option (SSet.OpenCube.{0} n d)) :
    ((Hom.app (indLift (rightPairingOf β)) (1 + n)).app d).toFun (y.map fstC) = lv β n d y := by
  have h1 : ((Hom.app (indLift (rightPairingOf β)) (n + 1)).app d).toFun (y.map insC) =
      rAt β n d y :=
    congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt d) (sph n) (Z.X (n + 1)) =>
      (e.app d (𝟙 d)).toFun y) (ind_fac (rightPairingOf β) n (n + 1) rfl d (oneR d))
  have h2 := (hom_insC (indLift (rightPairingOf β)) n d y).symm.trans h1
  exact iso_app_injective (eqToIso (congrArg Z.X (Nat.add_comm 1 n))) d
    (iso_app_injective (Z.act (n + 1) (cyc n) : Z.X (n + 1) ≅ Z.X (n + 1)) d h2)

theorem right_fac_of_left (g : indSpec ⟶ Z)
    (hg : ∀ n j (a : (sphA.X n).obj j), levelHom (C := SPt) ((leftIndPairing.f n).app j a) ≫
      (toLevel SPt j).map (Hom.app g (1 + n)) = levelHom (C := SPt) ((β.f n).app j a))
    (n k : ℕ) (h : n + 1 = k) (j : SimplexCategoryᵒᵖ) (l : S01.V.right.obj j) :
    levelHom (C := SPt) ((indPairing.f n k h).app j l) ≫ (toLevel SPt j).map (Hom.app g k) =
      levelHom (C := SPt) (((rightPairingOf β).f n k h).app j l) := by
  subst h
  refine Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => ?_)
  rcases l with _ | q
  · exact ((Hom.app g (n + 1)).app d).map_point
  have h3 : ((Hom.app g (1 + n)).app d).toFun (((sphA.X n).map (𝟙 d) x).map fstC) = lv β n d x :=
    congrArg (fun e : Quiver.Hom (V := EnrichedLevel SPt d) S0C1.V (Z.X (1 + n)) =>
      (e.app d (𝟙 d)).toFun (one0 d)) (hg n d x)
  rw [show (sphA.X n).map (𝟙 d) x = x from ConcreteCategory.congr_hom ((sphA.X n).map_id d) x]
    at h3
  exact (hom_insC g n d x).trans (congrArg (fun y => ((Z.act (n + 1) (cyc n)).hom.app d).toFun
    (((trZ Z n).app d).toFun y)) h3)

end LeftUniversalInd

def leftIndSmash : LeftTwistedSmash 1 S0C1 sphA where
  pt := indSpec
  ι := leftIndPairing
  universal Z β := by
    refine ⟨indLift (rightPairingOf β), fun n j a => ?_, fun g' hg => ?_⟩
    · refine Functor.functorHom_ext fun d f => Pointed.Hom.ext (funext fun x => ?_)
      rcases x with _ | ⟨⟨⟩, ⟨⟩⟩
      · exact ((Hom.app (indLift (rightPairingOf β)) (1 + n)).app d).map_point.trans
          ((levelHom (C := SPt) ((β.f n).app j a)).app d f).map_point.symm
      exact (left_eval_lift β n d _).trans (lv_face β n f a).symm
    · obtain ⟨g0, -, hu⟩ := indSmash.universal Z (rightPairingOf β)
      exact (hu g' (right_fac_of_left β g' hg)).trans
        (hu _ fun n k h j l => ind_fac (rightPairingOf β) n k h j l).symm

end LeftInduction

end

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Enriched.SmashProduct
