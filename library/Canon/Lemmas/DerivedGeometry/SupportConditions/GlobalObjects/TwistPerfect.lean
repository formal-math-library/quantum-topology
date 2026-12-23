import Canon.Lemmas.DerivedGeometry.DGModule.PerfectTransport
import Canon.Lemmas.DerivedGeometry.IndCoherent.AffineSmooth
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelPerfect
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.TwistSheaf
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.LocalHomology

/-!
# The sheaves of systems of finite modules over smooth levels are perfect

A finite module over a smooth algebra is perfect over a model of the algebra, and base change
keeps perfect modules.  So the sheaves of systems of finite modules over smooth levels with
descent are perfect.

## Main results

* `DerivedGeometry.IndexedModule.isPerfect_resolved`
* `DerivedGeometry.isPerfect_transported_modules`
* `DerivedGeometry.isPerfectObject_of_systems`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry.Prestack

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {J : Type (u + 1)} [SmallCategory J]
  {r : J ⥤ CommAlgCat.{u} k} {F : J ⥤ SemifreeAlgebraMaps k}
  (π : F ⋙ inducedFunctor _ ⟶ r ⋙ degreeZeroAlgebras k)

/-- The family of sections at a position, read by evaluation. -/
theorem sectionFamily_app_eq_eval {X S T K : SSet.{u}} (q : X ⟶ S) (g : K ⊗ T ⟶ S)
    (t : T _⦋0⦌) (v : K _⦋0⦌) (s : (MarkedPair.sectionsAt q g t : SSet.{u}) _⦋0⦌) :
    (MarkedPair.sectionFamily q g t).app _ (v, s) =
      (coCartesianSectionsEval q g v).app _ s.1 := by
  rw [MarkedPair.sectionFamily, MonoidalClosed.uncurry_natural_left, coCartesianSectionsEval,
    NatTrans.comp_app_apply]
  exact congrArg
    ((MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst ((ihom K).obj X) T)).app (op ⦋0⦌))
    (Prod.ext (SSet.const_app_vertex v s.1).symm rfl)

namespace IndexedModule

/-- **A finite module over a smooth algebra is perfect over a model.** -/
theorem isPerfect_resolved (hπ : ∀ j, IsHomologyBijective (π.app j)) (x : IndexedModule r)
    [Module.Finite x.value.ring x.value.module] (hsm : Algebra.Smooth k x.value.ring) :
    (resolved π x).module.toDGModule.IsPerfect := by
  classical
  let R := (resolved π x).alg.1
  have hneg : ∀ e : ℤ, e < 0 → R.obj.deg e = ⊥ := IsSemifree.deg_eq_bot (resolved π x).alg.2
  have hR : ∀ e : ℤ, e < 0 → ∀ a ∈ R.obj.deg e, a = 0 := fun e he a ha =>
    (Submodule.mem_bot k).1 (hneg e he ▸ ha)
  let e : R.zeroHomology ≃ₐ[k] x.value.ring :=
    AlgEquiv.ofRingEquiv (f := modelRingEquiv π hπ x) fun c =>
      (modelHom π x).hom.toAlgHom.commutes c
  have : Algebra.Smooth k R.zeroHomology := Algebra.Smooth.of_equiv e.symm
  have hdisc : ∀ n : ℤ, n ≠ 0 → (DGModule.self R.obj).HomologyVanishes n := fun n hn z hz => by
    have h₀ : (π.app x.base).hom.toAlgHom z = 0 :=
      CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := k) (A := (r.obj x.base : Type u)) hn
        ((π.app x.base).hom.map_mem hz.1)
    obtain ⟨w, hw⟩ := (hπ x.base).2 z hz.2 ⟨0, (map_zero _).trans h₀.symm⟩
    refine AddSubgroup.mem_map.2
      ⟨_, (DirectSum.decompose R.obj.deg w (n + 1)).2, ?_⟩
    refine (CommDGAlgCat.d_decompose (A := R) w (n + 1)).trans ?_
    rw [show R.obj.d w = z from hw, add_sub_cancel_right]
    exact DirectSum.decompose_of_mem_same R.obj.deg hz.1
  have hfinH : ∀ n, (DGModule.self R.obj).HasFiniteHomology n := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · refine ⟨{(1 : R.obj.carrier)}, ?_, fun z hz => AddSubgroup.mem_sup_left
        (AddSubgroup.subset_closure ⟨z, hz.1, hz.2, (1 : R.obj.carrier),
          Finset.mem_singleton_self _, mul_one (M := R.obj.carrier) z⟩)⟩
      rintro _ h
      obtain rfl := Finset.mem_singleton.1 h
      exact ⟨SetLike.one_mem_graded R.obj.deg, DGAlgCat.d_unit R.obj⟩
    · exact ⟨∅, fun z hz => absurd hz (Finset.notMem_empty z),
        (hdisc n hn).trans le_sup_right⟩
  have hM := bijective_resolvedValue π x
  have hcoh : (resolved π x).module.toDGModule.IsCoherent := by
    refine ⟨⟨0, 0, fun n hn => hM.2 n (by omega)⟩, fun n => ?_⟩
    rcases eq_or_ne n 0 with rfl | hn
    · refine (DGModule.hasFiniteHomology_iff_finite _).2 ⟨?_⟩
      obtain ⟨t, ht⟩ := (Module.Finite.fg_top : (⊤ : Submodule x.value.ring x.value.module).FG)
      choose c hc using fun v => hM.1.2 v
      refine ⟨t.image c, eq_top_iff.2 fun m _ => ?_⟩
      suffices h : ∀ v ∈ Submodule.span x.value.ring (t : Set x.value.module), ∀ m,
          resolvedValue π x m = v → m ∈ Submodule.span R.zeroHomology (t.image c : Set _) from
        h _ (ht ▸ Submodule.mem_top) m rfl
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        intro m hm
        obtain rfl := hM.1.1 (hm.trans (hc v).symm)
        exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem c hv))
      | zero =>
        intro m hm
        obtain rfl := hM.1.1 (hm.trans (map_zero _).symm)
        exact zero_mem _
      | add v w _ _ hv hw =>
        intro m hm
        obtain rfl : m = c v + c w :=
          hM.1.1 (hm.trans ((map_add _ _ _).trans (congrArg₂ (· + ·) (hc v) (hc w))).symm)
        exact add_mem (hv _ (hc v)) (hw _ (hc w))
      | smul a v _ hv =>
        intro m hm
        obtain rfl : m = e.symm a • c v := hM.1.1 (hm.trans
          ((resolvedValue_smul π x _ _).trans
            (congrArg₂ (· • ·) (e.apply_symm_apply a) (hc v))).symm)
        exact Submodule.smul_mem _ _ (hv _ (hc v))
    · exact ⟨∅, fun z hz => absurd hz (Finset.notMem_empty z),
        (hM.2 n hn).trans le_sup_right⟩
  exact (isRetractOfFinite_of_isCoherent_of_smooth hR hfinH hdisc ‹_› hcoh).isPerfect

end IndexedModule

/-- **The pushed modules of finite modules over smooth levels are perfect.** -/
theorem isPerfect_transported_modules (hπ : ∀ j, IsHomologyBijective (π.app j))
    (H : nerve J ⊗ Δ[1] ⟶ DGAlgebra k) (G : nerve (IndexedModule r) ⊗ Δ[1] ⟶ moduleFamily k)
    (hG : G ≫ moduleFamilyProj k =
      lift (nerveMap (IndexedModule.proj r) ▷ Δ[1] ≫ H) (SSet.const (NFin.pt.{u + 1} 1)))
    (hG₀ : ι₀ ≫ G = DGModulePair.sectionMap (IndexedModule.toPair π))
    (hGc : ∀ x : (nerve (IndexedModule r)) _⦋0⦌, IsCoCartesianEdge (moduleFamilyProj k)
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ G)))
    (x : IndexedModule r) [Module.Finite x.value.ring x.value.module]
    (hsm : Algebra.Smooth k x.value.ring) :
    ∀ a, ((tupleOf ((ι₁ ≫ G).app (op ⦋0⦌) (nerveEquiv.symm x))).obj a).toDGModule.IsPerfect := by
  let v : (nerve (IndexedModule r)) _⦋0⦌ := nerveEquiv.symm x
  let g := lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ G
  have hend : ∀ i : Fin 2, (moduleFamily k).δ i.rev (SSet.yonedaEquiv g) =
      (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ G).app (op ⦋0⦌) v := fun i => by
    refine (SSet.δ_naturality_apply g i.rev _).symm.trans (congrArg (G.app (op ⦋0⦌)) ?_)
    refine Prod.ext rfl ?_
    refine SSet.stdSimplex.ext _ _ fun l => ?_
    fin_cases i <;> fin_cases l <;> rfl
  have h₁ : (moduleFamily k).δ 0 (SSet.yonedaEquiv g) = (ι₁ ≫ G).app (op ⦋0⦌) v := hend 1
  rw [← h₁]
  refine isPerfect_δ_zero_of_isCoCartesianEdge (hGc v) ?_ ?_
  · exact congrArg (fun f : _ ⟶ _ => (f.app (op ⦋1⦌) (SSet.yonedaEquiv (lift (SSet.const v)
      (𝟙 (Δ[1] : SSet.{u + 1}))))).2) hG
  · rw [show (moduleFamily k).δ 1 (SSet.yonedaEquiv g) = (ι₀ ≫ G).app (op ⦋0⦌) v from hend 0, hG₀]
    intro a
    exact IndexedModule.isPerfect_resolved π hπ x hsm

/-- An invertible edge of the family of modules over the identity of one position has perfect
source when its target is perfect. -/
theorem isPerfect_δ_one_of_isInvertibleEdge {x y : (moduleFamily k) _⦋0⦌} (e : SSet.Edge x y)
    (he : IsInvertibleEdge e)
    (hp : ((moduleFamilyProj k).app _ e.edge).2 = NFin.{u + 1}.σ 0 (NFin.pt 1))
    (hy : ∀ a, ((tupleOf y).obj a).toDGModule.IsPerfect) :
    ∀ a, ((tupleOf x).obj a).toDGModule.IsPerfect := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensorObj (DGAlgebra k) NFin.{u + 1}
  have := quasicategory_moduleFamily k
  obtain ⟨I⟩ := he.nonempty_invStruct
  let p := moduleFamilyProj k ≫ snd _ _
  let J' := (I.map p).ofEq (hom' := SSet.Edge.id (NFin.pt.{u + 1} 1)) hp
  have hid : J'.inv = SSet.Edge.id _ := by
    refine nerve.homEquiv.injective ?_
    have h' := nerve.homEquiv_comp J'.homInvId
    have h₀ := nerve.homEquiv_id (NFin.pt.{u + 1} 1)
    exact ((Category.id_comp _).symm.trans (congrArg (· ≫ _) h₀.symm)).trans h'
  have hinv : ((moduleFamilyProj k).app _ I.inv.edge).2 = NFin.{u + 1}.σ 0 (NFin.pt 1) :=
    congrArg SSet.Edge.edge hid
  have hc := isCoCartesianEdge_of_isInvertibleEdge (innerFibration_moduleFamilyProj k) I.inv
    ⟨(SSet.Edge.InvStruct.invStructInv I).ofEq rfl⟩
  rw [← I.inv.tgt_eq]
  exact isPerfect_δ_zero_of_isCoCartesianEdge hc hinv (fun a => by
    revert a
    rw [I.inv.src_eq]
    exact hy)

variable (hR : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (M : SemifreeModule R.1.obj),
  M.IsRetractOfFinite → IsDualisable (modProj (algebraVertex R)) (moduleObject R M))

include hR in
/-- **The sheaves of systems of finite modules over smooth levels are perfect**, in the form of
`exists_sheaves_of_systems`. -/
theorem isPerfectObject_of_systems (Y : Prestack k) (L : nerve J ⟶ (dgPoints Y : SSet.{u + 1}))
    (hd : MarkedPair.Descends (moduleFamilyProj k)
      (MarkedPair.baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) L)
    (hπ : ∀ j, IsHomologyBijective (π.app j))
    (H : nerve J ⊗ Δ[1] ⟶ DGAlgebra k) (G : nerve (IndexedModule r) ⊗ Δ[1] ⟶ moduleFamily k)
    (hG : G ≫ moduleFamilyProj k =
      lift (nerveMap (IndexedModule.proj r) ▷ Δ[1] ≫ H) (SSet.const (NFin.pt.{u + 1} 1)))
    (hG₀ : ι₀ ≫ G = DGModulePair.sectionMap (IndexedModule.toPair π))
    (hGc : ∀ x : (nerve (IndexedModule r)) _⦋0⦌, IsCoCartesianEdge (moduleFamilyProj k)
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ G)))
    {ι : Type (u + 1)} [SmallCategory ι] {V : ι ⥤ BaseChangeSystem r}
    (hsm : ∀ j, Algebra.Smooth k (r.obj j))
    (hfin : ∀ a j, Module.Finite (r.obj j) ((V.obj a).obj j))
    {D : nerve ι ⟶ (QCoh Y : SSet.{u + 1})} {Φ : nerve J ⊗ (nerve ι ⊗ Δ[1]) ⟶ moduleFamily k}
    (hΦ : Φ ≫ moduleFamilyProj k =
      fst _ _ ≫ lift (L ≫ dgPoints.algebra Y) (SSet.const (NFin.pt.{u + 1} 1)))
    (hΦ₀ : nerve J ◁ ι₀ ≫ Φ = L ▷ nerve ι ≫ (dgPoints Y : SSet.{u + 1}) ◁ D ≫
      MarkedPair.sectionFamily (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1))
    (hΦ₁ : nerve J ◁ ι₁ ≫ Φ = (nerveProdIso J ι).inv ≫
      nerveMap (BaseChangeSystem.familySection V) ≫ ι₁ ≫ G)
    (hΦi : ∀ (j : (nerve J) _⦋0⦌) (a : (nerve ι) _⦋0⦌), IsInvertibleEdge
      (Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const j) (lift (SSet.const a) (𝟙 Δ[1])) ≫ Φ))))
    (a : (nerve ι) _⦋0⦌) : IsPerfectObject Y (D.app _ a) := by
  refine isPerfectObject_of_descends hR Y L hd fun j => ?_
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective j
  obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective a
  let jv : (nerve J) _⦋0⦌ := nerveEquiv.symm b
  let av : (nerve ι) _⦋0⦌ := nerveEquiv.symm i
  let g := lift (SSet.const jv) (lift (SSet.const av) (𝟙 (Δ[1] : SSet.{u + 1}))) ≫ Φ
  have hend : ∀ l : Fin 2, (moduleFamily k).δ l.rev (SSet.yonedaEquiv g) =
      (nerve J ◁ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm l)) ≫ Φ).app (op ⦋0⦌)
        ((jv, av) : (nerve J ⊗ nerve ι : SSet.{u + 1}) _⦋0⦌) := fun l => by
    refine (SSet.δ_naturality_apply g l.rev _).symm.trans (congrArg (Φ.app (op ⦋0⦌)) ?_)
    refine Prod.ext rfl (Prod.ext rfl ?_)
    refine SSet.stdSimplex.ext _ _ fun m => ?_
    fin_cases l <;> fin_cases m <;> rfl
  have hp : ((moduleFamilyProj k).app _ (SSet.yonedaEquiv g)).2 =
      NFin.{u + 1}.σ 0 (NFin.pt 1) :=
    congrArg (fun f : _ ⟶ _ => (f.app (op ⦋1⦌) (SSet.yonedaEquiv (lift (SSet.const jv)
      (lift (SSet.const av) (𝟙 (Δ[1] : SSet.{u + 1})))))).2) hΦ
  have key := isPerfect_δ_one_of_isInvertibleEdge (SSet.Edge.mk' (SSet.yonedaEquiv g))
    (hΦi jv av) hp
  rw [show (moduleFamily k).δ 1 (SSet.yonedaEquiv g) = (evaluation Y (L.app _ jv) ≫
      (Mod _).ι).app _ (D.app _ av).1 by
    refine (hend 0).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ₀ (op ⦋0⦌))
      ((jv, av) : (nerve J ⊗ nerve ι : SSet.{u + 1}) _⦋0⦌)).trans ?_
    rw [show evaluation Y (L.app _ jv) ≫ (Mod _).ι = coCartesianSectionsEval (moduleFamilyProj k)
      (dgPoints.algebra Y ▷ NFin.{u + 1}) (L.app _ jv) from Subcomplex.lift_ι _ _]
    exact sectionFamily_app_eq_eval _ _ _ (L.app _ jv) (D.app _ av)] at key
  refine key ?_
  rw [show (moduleFamily k).δ 0 (SSet.yonedaEquiv g) = (ι₁ ≫ G).app (op ⦋0⦌)
      (nerveEquiv.symm ((BaseChangeSystem.familySection V).obj (b, i))) by
    refine (hend 1).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ₁ (op ⦋0⦌))
      ((jv, av) : (nerve J ⊗ nerve ι : SSet.{u + 1}) _⦋0⦌)).trans ?_
    exact congrArg ((ι₁ ≫ G).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)]
  have : Module.Finite ((BaseChangeSystem.familySection V).obj (b, i)).value.ring
      ((BaseChangeSystem.familySection V).obj (b, i)).value.module := hfin i b
  exact isPerfect_transported_modules π hπ H G hG hG₀ hGc _ (hsm b)

end DerivedGeometry

end
