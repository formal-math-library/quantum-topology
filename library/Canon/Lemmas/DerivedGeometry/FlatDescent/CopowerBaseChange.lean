import Canon.Lemmas.DerivedGeometry.AnimatedDG.Conservative
import Canon.Lemmas.DerivedGeometry.EtaleLift.ModelComparison
import Canon.Lemmas.DerivedGeometry.Sieves.EtaleCobaseChange
import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology

/-!
# Copowers of a cobase change as values of a functor

Let `E` be a cell extension of `R`, let `μ` map the copowers of `E` to a functor `K` on finite sets
and let `v : R ⟶ R'`, `r : R' ⟶ K 0` with `r` bijective on homology factor `μ` at the empty set.
If `K` is flat over `R'` and the values of `μ` are pushouts on `H₀`, then the copowers of the
cobase change of `E` along `v` are `K` up to maps bijective on homology, provided that cobase
change is flat.
So a functor of algebras that keeps such squares and flat maps carries Čech conerves to Čech
conerves.

## Main definitions and results

* `DerivedGeometry.CellExtension.copowerComparison`: the map of functors.
* `DerivedGeometry.CellExtension.isHomologyBijective_copowerComparison`: it is bijective on
  homology.
-/

universe w u

open CategoryTheory CommDGAlgCat

noncomputable section

/-- A map following a flat one with flat composite is bijective on homology when it is on `H₀`. -/
theorem CommDGAlgCat.isHomologyBijective_of_isFlatMap_comp {k : Type u} [CommRing k]
    {A B C : CommDGAlgCat.{u} k} {f : A ⟶ B} {g : B ⟶ C} (hf : IsFlatMap f)
    (hfg : IsFlatMap (f ≫ g)) (h : Function.Bijective (homologyZeroMap g)) :
    DerivedGeometry.IsHomologyBijective g := by
  refine DerivedGeometry.isHomologyBijective_of_bijective_homologyModuleMap g fun n => ?_
  have : RingHomCompTriple (homologyZeroMap f) (homologyZeroMap g) (homologyZeroMap (f ≫ g)) :=
    ⟨(homologyZeroMap_comp f g).symm⟩
  have hn := hfg.2 n
  rw [show homologyModuleMap (f ≫ g) n = (homologyModuleMap g n).comp (homologyModuleMap f n)
    from LinearMap.ext fun x => by obtain ⟨x, rfl⟩ := toHomologyModule_surjective n x; rfl] at hn
  exact LinearMap.IsSemilinearBaseChange.bijective_of_comp h (hf.2 n) hn

namespace DerivedGeometry.CellExtension

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R R' : CommDGAlgCat.{u} k}
  (E : CellExtension R) (v : R ⟶ R')

/-- The map from the copowers to those of the cobase change. -/
def copowerPush (n : ℕ) : E.copower n ⟶ (E.push v).copower n :=
  (E.existsUnique_copower n (v ≫ (E.push v).copowerBase n)
    (fun i => E.pushHom v ≫ (E.push v).copowerPoint n i) fun i => by
      rw [← Category.assoc, E.incl_pushHom, Category.assoc, incl_copowerPoint]).choose

theorem copowerBase_copowerPush (n : ℕ) :
    E.copowerBase n ≫ E.copowerPush v n = v ≫ (E.push v).copowerBase n :=
  (E.existsUnique_copower n _ _ fun i => by
    rw [← Category.assoc, E.incl_pushHom, Category.assoc, incl_copowerPoint]).choose_spec.1.1

theorem copowerPoint_copowerPush (n : ℕ) (i : Fin n) :
    E.copowerPoint n i ≫ E.copowerPush v n = E.pushHom v ≫ (E.push v).copowerPoint n i :=
  (E.existsUnique_copower n _ _ fun i => by
    rw [← Category.assoc, E.incl_pushHom, Category.assoc, incl_copowerPoint]).choose_spec.1.2 i

theorem copowerIncl_copowerPush (n : ℕ) :
    E.copowerIncl n ≫ E.copowerPush v (n + 1) =
      E.copowerPush v n ≫ (E.push v).copowerIncl n := by
  refine E.copower_hom_ext ?_ fun i => ?_
  · rw [← Category.assoc, ← copowerBase_succ, copowerBase_copowerPush, copowerBase_succ,
      ← Category.assoc, ← Category.assoc, copowerBase_copowerPush]
  · rw [← Category.assoc, ← copowerPoint_succ, copowerPoint_copowerPush, copowerPoint_succ,
      ← Category.assoc, ← Category.assoc, copowerPoint_copowerPush]

/-- Maps out of the ring `H₀` of a cobase change are known on those of the two algebras. -/
theorem zeroRing_push_hom_ext {A B : CommDGAlgCat.{u} k} (E : CellExtension A) (φ : A ⟶ B)
    (hA : IsSemifree A) (hB : IsSemifree B) {T : CommRingCat.{u}}
    {F F' : zeroRing (E.push φ).total ⟶ T}
    (h₁ : zeroRingMap (E.push φ).incl ≫ F = zeroRingMap (E.push φ).incl ≫ F')
    (h₂ : zeroRingMap (E.pushHom φ) ≫ F = zeroRingMap (E.pushHom φ) ≫ F') : F = F' := by
  let e := (zeroClassEquiv (E.push φ).total).toRingHom
  let G := (CommRingCat.Hom.hom F).comp e
  let G' := (CommRingCat.Hom.hom F').comp e
  have hbase : ∀ x, G (mapZeroHomology (E.push φ).incl x) =
      G' (mapZeroHomology (E.push φ).incl x) := fun x => by
    show F.hom (zeroClassEquiv (E.push φ).total (mapZeroHomology (E.push φ).incl x)) =
      F'.hom (zeroClassEquiv (E.push φ).total (mapZeroHomology (E.push φ).incl x))
    rw [mapZeroHomology_eq_zeroHomologyMap, zeroClassEquiv_zeroHomologyMap]
    exact ConcreteCategory.congr_hom h₁ (zeroClassEquiv B x)
  let _ : Algebra k T := (G.comp (algebraMap k _)).toAlgebra
  let P : (E.push φ).total.zeroHomology →ₐ[k] T := { G with commutes' := fun _ => rfl }
  let P' : (E.push φ).total.zeroHomology →ₐ[k] T :=
    { G' with
      commutes' := fun r => by
        show G' (algebraMap k _ r) = G (algebraMap k _ r)
        rw [← AlgHom.commutes (mapZeroHomology (E.push φ).incl) r]
        exact (hbase _).symm }
  obtain ⟨GB⟩ := FreeGenerators.nonempty_of_isSemifree hB
  obtain ⟨GE⟩ := FreeGenerators.nonempty_of_isSemifree (isSemifree_total E hA)
  obtain ⟨GE'⟩ := FreeGenerators.nonempty_of_isSemifree (isSemifree_total (E.push φ) hB)
  have h : P = P' := zeroHomology_push_hom_ext (E := E) φ GB GE GE' hbase fun x => by
    show F.hom (zeroClassEquiv (E.push φ).total (mapZeroHomology (E.pushHom φ) x)) =
      F'.hom (zeroClassEquiv (E.push φ).total (mapZeroHomology (E.pushHom φ) x))
    rw [mapZeroHomology_eq_zeroHomologyMap, zeroClassEquiv_zeroHomologyMap]
    exact ConcreteCategory.congr_hom h₂ (zeroClassEquiv E.total x)
  refine CommRingCat.hom_ext (RingHom.ext fun y => ?_)
  have := DFunLike.congr_fun h ((zeroClassEquiv (E.push φ).total).symm y)
  show F.hom y = F'.hom y
  rw [← (zeroClassEquiv (E.push φ).total).apply_symm_apply y]
  exact this

variable {v}

/-- Maps out of `H₀` of a copower of the cobase change are known on `H₀` of the copower and of
the base. -/
theorem zeroRing_copower_hom_ext (hR : IsSemifree R) (hR' : IsSemifree R') :
    ∀ (n : ℕ) {T : CommRingCat.{u}} {F F' : zeroRing ((E.push v).copower n) ⟶ T},
      zeroRingMap (E.copowerPush v n) ≫ F = zeroRingMap (E.copowerPush v n) ≫ F' →
      zeroRingMap ((E.push v).copowerBase n) ≫ F = zeroRingMap ((E.push v).copowerBase n) ≫ F' →
      F = F'
  | 0, T, F, F', _, hb => by
    have e : zeroRingMap ((E.push v).copowerBase 0) = 𝟙 _ := zeroRingMap_id R'
    rw [e] at hb
    exact (Category.id_comp F).symm.trans (hb.trans (Category.id_comp F'))
  | n + 1, T, F, F', hp, hb => by
    have hb' : ∀ {G : zeroRing ((E.push v).copower (n + 1)) ⟶ T},
        zeroRingMap ((E.push v).copowerBase (n + 1)) ≫ G =
          zeroRingMap ((E.push v).copowerBase n) ≫ zeroRingMap ((E.push v).copowerIncl n) ≫ G :=
      fun {G} => (congrArg (· ≫ G) ((congrArg zeroRingMap ((E.push v).copowerBase_succ n)).trans
        (zeroRingMap_comp _ _))).trans (Category.assoc _ _ _)
    refine zeroRing_push_hom_ext (E.push v) ((E.push v).copowerBase n) hR'
      (isSemifree_copower (E := E.push v) hR' n) ?_ ?_
    · refine zeroRing_copower_hom_ext hR hR' n ?_ (hb'.symm.trans (hb.trans hb'))
      have e : zeroRingMap (E.copowerPush v n) ≫ zeroRingMap ((E.push v).copowerIncl n) =
          zeroRingMap (E.copowerIncl n) ≫ zeroRingMap (E.copowerPush v (n + 1)) := by
        rw [← zeroRingMap_comp, ← copowerIncl_copowerPush, zeroRingMap_comp]
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) e).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ F') e)).symm
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hp).trans (Category.assoc _ _ _).symm)
    · have e : zeroRingMap (E.pushHom v) ≫
          zeroRingMap ((E.push v).pushHom ((E.push v).copowerBase n)) =
            zeroRingMap (E.copowerPoint (n + 1) 0) ≫ zeroRingMap (E.copowerPush v (n + 1)) := by
        rw [← zeroRingMap_comp, ← zeroRingMap_comp, copowerPoint_copowerPush, copowerPoint_zero]
        rfl
      have e' : zeroRingMap (E.push v).incl ≫
          zeroRingMap ((E.push v).pushHom ((E.push v).copowerBase n)) =
            zeroRingMap ((E.push v).copowerBase (n + 1)) := by
        exact (zeroRingMap_comp _ _).symm.trans (congrArg zeroRingMap
          ((congrArg ((E.push v).incl ≫ ·) ((E.push v).copowerPoint_zero n)).symm.trans
            ((E.push v).incl_copowerPoint (n + 1) 0)))
      refine zeroRing_push_hom_ext E v hR hR' ?_ ?_
      · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) e').trans
          (hb.trans ((congrArg (· ≫ F') e').symm.trans (Category.assoc _ _ _))))
      · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) e).trans ?_)
        refine Eq.trans ?_ ((congrArg (· ≫ F') e).symm.trans (Category.assoc _ _ _))
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hp).trans (Category.assoc _ _ _).symm)

omit [Algebra ℚ k] in
/-- Squares with two opposite sides bijective on `H₀` are pushouts on `H₀`. -/
theorem isPushout_zeroRingMap_of_bijective {A B A' B' : CommDGAlgCat.{u} k} {f : A ⟶ B}
    {g : A ⟶ A'} {g' : B ⟶ B'} {f' : A' ⟶ B'} (h : f ≫ g' = g ≫ f')
    (hf : Function.Bijective (homologyZeroMap f)) (hf' : Function.Bijective (homologyZeroMap f')) :
    IsPushout (zeroRingMap f) (zeroRingMap g) (zeroRingMap g') (zeroRingMap f') := by
  have : IsIso (zeroRingMap f) := (ConcreteCategory.isIso_iff_bijective _).2 hf
  have : IsIso (zeroRingMap f') := (ConcreteCategory.isIso_iff_bijective _).2 hf'
  exact IsPushout.of_horiz_isIso ⟨by rw [← zeroRingMap_comp, ← zeroRingMap_comp, h]⟩

variable (v) {K : FintypeCat.Skeleton.{w} ⥤ CommDGAlgCat.{u} k} (μ : E.copowerFunctor ⟶ K)
  (r : R' ⟶ K.obj (FintypeCat.Skeleton.mk 0))
  (hv : v ≫ r = μ.app (FintypeCat.Skeleton.mk 0))

/-- The map from the empty set. -/
abbrev fromEmpty (a : FintypeCat.Skeleton.{w}) : FintypeCat.Skeleton.mk 0 ⟶ a :=
  fun i => i.down.elim0

include hv

theorem copowerBase_app (a : FintypeCat.Skeleton.{w}) :
    E.copowerBase a.len ≫ μ.app a = v ≫ r ≫ K.map (fromEmpty a) := by
  have e : (E.copowerFunctor).map (fromEmpty a) = E.copowerBase a.len := by
    refine E.copower_hom_ext (n := 0) ?_ fun i => i.elim0
    exact (E.copowerBase_copowerMap _).trans (Category.id_comp _).symm
  rw [← Category.assoc, hv]
  exact (congrArg (· ≫ μ.app a) e.symm).trans (μ.naturality _)

theorem incl_copowerPoint_app (a : FintypeCat.Skeleton.{w}) (i : Fin a.len) :
    E.incl ≫ E.copowerPoint a.len i ≫ μ.app a = v ≫ r ≫ K.map (fromEmpty a) := by
  rw [← E.copowerBase_app v μ r hv]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ μ.app a) (E.incl_copowerPoint _ i))

/-- The value of the comparison. -/
def copowerComparisonApp (a : FintypeCat.Skeleton.{w}) :
    (E.push v).copower a.len ⟶ K.obj a :=
  ((E.push v).existsUnique_copower a.len (r ≫ K.map (fromEmpty a))
    (fun i => E.pushDesc v (r ≫ K.map (fromEmpty a)) (E.copowerPoint a.len i ≫ μ.app a)
      (E.incl_copowerPoint_app v μ r hv a i))
    fun _ => E.incl_pushDesc _ _ _ _).choose

theorem copowerBase_copowerComparisonApp (a : FintypeCat.Skeleton.{w}) :
    (E.push v).copowerBase a.len ≫ E.copowerComparisonApp v μ r hv a = r ≫ K.map (fromEmpty a) :=
  ((E.push v).existsUnique_copower a.len (r ≫ K.map (fromEmpty a))
    (fun i => E.pushDesc v (r ≫ K.map (fromEmpty a)) (E.copowerPoint a.len i ≫ μ.app a)
      (E.incl_copowerPoint_app v μ r hv a i))
    fun _ => E.incl_pushDesc _ _ _ _).choose_spec.1.1

theorem copowerPoint_copowerComparisonApp (a : FintypeCat.Skeleton.{w}) (i : Fin a.len) :
    (E.push v).copowerPoint a.len i ≫ E.copowerComparisonApp v μ r hv a =
      E.pushDesc v (r ≫ K.map (fromEmpty a)) (E.copowerPoint a.len i ≫ μ.app a)
        (E.incl_copowerPoint_app v μ r hv a i) :=
  ((E.push v).existsUnique_copower a.len (r ≫ K.map (fromEmpty a))
    (fun i => E.pushDesc v (r ≫ K.map (fromEmpty a)) (E.copowerPoint a.len i ≫ μ.app a)
      (E.incl_copowerPoint_app v μ r hv a i))
    fun _ => E.incl_pushDesc _ _ _ _).choose_spec.1.2 i

/-- **The comparison of the copowers of a cobase change with a functor.** -/
def copowerComparison : (E.push v).copowerFunctor ⟶ K where
  app := E.copowerComparisonApp v μ r hv
  naturality a b f := by
    have hf : K.map (fromEmpty a) ≫ K.map f = K.map (fromEmpty b) := by
      rw [← K.map_comp]
      exact congrArg K.map (funext fun i => i.down.elim0)
    let α : Fin a.len → Fin b.len := fun i => (f ⟨i⟩).down
    refine (E.push v).copower_hom_ext ?_ fun i => ?_
    · show (E.push v).copowerBase a.len ≫ (E.push v).copowerMap α ≫ _ = _
      rw [← Category.assoc, copowerBase_copowerMap, copowerBase_copowerComparisonApp]
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine Eq.trans ?_ (congrArg (· ≫ K.map f)
        (E.copowerBase_copowerComparisonApp v μ r hv a)).symm
      rw [Category.assoc, hf]
    · show (E.push v).copowerPoint a.len i ≫ (E.push v).copowerMap α ≫ _ = _
      rw [← Category.assoc, copowerPoint_copowerMap, copowerPoint_copowerComparisonApp]
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine Eq.trans ?_ (congrArg (· ≫ K.map f)
        (E.copowerPoint_copowerComparisonApp v μ r hv a i)).symm
      refine (E.isPushout_pushHom v).hom_ext ?_ ?_
      · rw [← Category.assoc, pushHom_pushDesc, pushHom_pushDesc]
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        refine Eq.trans ?_ (congrArg (E.copowerPoint a.len i ≫ ·) (μ.naturality f))
        refine Eq.trans ?_ (Category.assoc _ _ _)
        exact congrArg (· ≫ μ.app b) (E.copowerPoint_copowerMap α i).symm
      · rw [← Category.assoc, incl_pushDesc, incl_pushDesc, Category.assoc, hf]

/-- The comparison restricts to `μ` on the copowers. -/
theorem copowerPush_copowerComparison (a : FintypeCat.Skeleton.{w}) :
    E.copowerPush v a.len ≫ E.copowerComparisonApp v μ r hv a = μ.app a := by
  refine E.copower_hom_ext ?_ fun i => ?_
  · rw [← Category.assoc, copowerBase_copowerPush, Category.assoc,
      copowerBase_copowerComparisonApp, E.copowerBase_app v μ r hv]
  · rw [← Category.assoc, copowerPoint_copowerPush, Category.assoc,
      copowerPoint_copowerComparisonApp, pushHom_pushDesc]

/-- **The comparison is bijective on homology** when the values of `μ` are, on `H₀`, the
pushouts of its value at the empty set. -/
theorem isHomologyBijective_copowerComparison (hR : IsSemifree R) (hR' : IsSemifree R')
    (hflat : IsFlatMap (E.push v).incl)
    (hμ : ∀ a : FintypeCat.Skeleton.{w},
      IsPushout (zeroRingMap (μ.app (FintypeCat.Skeleton.mk 0)))
        (zeroRingMap (E.copowerBase a.len)) (zeroRingMap (K.map (fromEmpty a)))
        (zeroRingMap (μ.app a : E.copower a.len ⟶ K.obj a)))
    (hr : IsHomologyBijective r) (hK : ∀ a, IsFlatMap (K.map (fromEmpty a)))
    (a : FintypeCat.Skeleton.{w}) :
    IsHomologyBijective ((E.copowerComparison v μ r hv).app a) := by
  show IsHomologyBijective (E.copowerComparisonApp v μ r hv a)
  refine isHomologyBijective_of_isFlatMap_comp (isFlatMap_copowerBase (E := E.push v) hR' hflat
    a.len) ?_ ?_
  · rw [copowerBase_copowerComparisonApp]
    exact (isFlatMap_of_isHomologyBijective hr).comp (hK a)
  let κ := zeroRingMap (E.copowerComparisonApp v μ r hv a)
  have hb : zeroRingMap ((E.push v).copowerBase a.len) ≫ κ =
      zeroRingMap r ≫ zeroRingMap (K.map (fromEmpty a)) := by
    rw [← zeroRingMap_comp, ← zeroRingMap_comp, copowerBase_copowerComparisonApp]
  have hp : zeroRingMap (E.copowerPush v a.len) ≫ κ =
      zeroRingMap (μ.app a : E.copower a.len ⟶ K.obj a) :=
    (zeroRingMap_comp _ _).symm.trans
      (congrArg zeroRingMap (E.copowerPush_copowerComparison v μ r hv a))
  have : IsIso (zeroRingMap r) := (ConcreteCategory.isIso_iff_bijective _).2
    (bijective_homologyZeroMap_of_isHomologyBijective hr)
  let ψ := (hμ a).desc (inv (zeroRingMap r) ≫ zeroRingMap ((E.push v).copowerBase a.len))
    (zeroRingMap (E.copowerPush v a.len)) (by
      refine (congrArg (fun f => zeroRingMap f ≫ _) hv.symm).trans ?_
      refine ((congrArg (· ≫ _) (zeroRingMap_comp v r)).trans (Category.assoc _ _ _)).trans ?_
      rw [IsIso.hom_inv_id_assoc]
      exact ((zeroRingMap_comp _ _).symm.trans
        (congrArg zeroRingMap (E.copowerBase_copowerPush v a.len)).symm).trans
          (zeroRingMap_comp _ _))
  have h₂ : ψ ≫ κ = 𝟙 _ := by
    refine (hμ a).hom_ext ?_ ?_
    · rw [IsPushout.inl_desc_assoc, Category.assoc, hb, IsIso.inv_hom_id_assoc, Category.comp_id]
    · exact ((hμ a).inr_desc_assoc _ _ _ κ).trans (hp.trans (Category.comp_id _).symm)
  have h₁ : κ ≫ ψ = 𝟙 _ := by
    refine E.zeroRing_copower_hom_ext hR hR' a.len ?_ ?_
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ψ) hp).trans ?_)
      exact ((hμ a).inr_desc _ _ _).trans (Category.comp_id _).symm
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ψ) hb).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((hμ a).inl_desc _ _ _)).trans ?_)
      rw [IsIso.hom_inv_id_assoc, Category.comp_id]
  have : IsIso κ := ⟨ψ, h₁, h₂⟩
  exact ConcreteCategory.bijective_of_isIso κ

end DerivedGeometry.CellExtension

end
