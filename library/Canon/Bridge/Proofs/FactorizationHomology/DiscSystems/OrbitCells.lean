/-
The comparisons of the linear functors at smaller discs inside families are coherent.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.OrbitComparisons

/-!
# Coherence of the comparisons at smaller discs

The linear functor of smaller discs inside a family is that of the family after the morphism of the
configuration, naturally in the paths of both, compatibly with composition of configurations and
with renumbering, splitting and forgetting.

* `PlaneProducts.Transfer.cell_natural`, `PlaneProducts.Transfer.cell_natural_config`
* `PlaneProducts.Transfer.cell_comp`
-/

open CategoryTheory Limits MonoidalCategory Canon
open FactorizationHomology.Bridge.DiskFunctor
open PrTensor

noncomputable section

namespace FactorizationHomology.Bridge

universe w vC uC uY uZ u v uA vA uE vE uF vF

/-- A map given as a composite of two commutes when both do. -/
theorem comp_square_of_eq {Y : Type*} [Category Y] {a a' b b' c c' : Y} {θ : a ⟶ c} {θ' : a' ⟶ c'}
    {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'} {l : a ⟶ a'} {m : b ⟶ b'} {t : c ⟶ c'}
    (hθ : θ = f ≫ g) (hθ' : θ' = f' ≫ g') (h₁ : f ≫ m = l ≫ f') (h₂ : m ≫ g' = g ≫ t) :
    θ ≫ t = l ≫ θ' := by
  rw [hθ, hθ', Category.assoc, ← h₂, reassoc_of% h₁]

/-- The comparison at whole discs inside smaller discs, as a rearrangement. -/
theorem whole_rearrange {Y : Type*} [Category Y] {a b b' c d e f g h : Y} {i : a ⟶ b}
    {l : b ⟶ c} {ct : c ⟶ g} {K : a ⟶ d} {mu' : d ⟶ e} {θ : e ⟶ f} {cs' : f ⟶ g} {j : b ⟶ b'}
    {K₀ : b' ⟶ e} {k₀ : b' ⟶ h} {θi : h ⟶ e} {cs : c ⟶ h} {t : h ⟶ f} {mu : a ⟶ b'}
    (hK : K ≫ mu' = mu ≫ K₀) (hmu : mu = i ≫ j) (hK₀ : K₀ = k₀ ≫ θi) (hθ : θi ≫ θ = t)
    (hj : j ≫ k₀ = l ≫ cs) (hcs : cs ≫ t ≫ cs' = ct) {k₁ : d ⟶ g} (hk : k₁ = mu' ≫ θ ≫ cs') :
    (i ≫ l ≫ 𝟙 c) ≫ ct = K ≫ k₁ := by
  subst hmu hK₀ hθ hcs hk
  simp only [Category.assoc] at hK
  simp only [Category.assoc, Category.id_comp, reassoc_of% hK, reassoc_of% hj]

/-- Comparisons at configurations in turn, as a rearrangement. -/
theorem cell_rearrange {Y : Type*} [Category Y] {a b c d e f g z : Y} {K : a ⟶ f} {t : f ⟶ g}
    {mh : a ⟶ b} {mi : b ⟶ a} {Kd : b ⟶ c} {Ke : c ⟶ g} {l : a ⟶ d} {l' : a ⟶ z} {cs : d ⟶ e}
    {θi : d ⟶ f} {θi' : e ⟶ g} {k₁ : c ⟶ e} {o : z ⟶ d}
    (hi : mh ≫ mi = 𝟙 a) (ho : l' ≫ o = l) (hK : K = l ≫ θi) (hcs : cs ≫ θi' = θi ≫ t)
    (hKe : Ke = k₁ ≫ θi') (key : (mi ≫ l' ≫ o) ≫ cs = Kd ≫ k₁) :
    K ≫ t = mh ≫ Kd ≫ Ke := by
  subst hK hKe ho
  rw [← reassoc_of% key]
  simp only [Category.assoc, reassoc_of% hi, hcs]

/-- An operation at whole discs, as a rearrangement. -/
theorem op_rearrange {Y : Type*} [Category Y] {a a' b b₁ c d d₁ d₂ g g' h : Y} {mh : a ⟶ b}
    {Ff : b ⟶ b₁} {u : b₁ ⟶ c} {θ : c ⟶ g} {c₁ : g ⟶ g'} {l : a ⟶ d} {c₂ : d ⟶ d₁}
    {o' : d₁ ⟶ g'} {e : a ⟶ a'} [Epi e] {f : a' ⟶ c} {k : a' ⟶ d₂} {c₃ : d ⟶ d₂} {c₄ : d₁ ⟶ d₂}
    {o : d₂ ⟶ h} {c₅ : g' ⟶ h} {t : g ⟶ h}
    (hw : (mh ≫ Ff) ≫ u ≫ θ ≫ c₁ = l ≫ c₂ ≫ o') (hu : mh ≫ Ff ≫ u = e ≫ f)
    (hl : e ≫ k = l ≫ c₃) (h₃ : c₂ ≫ c₄ = c₃) (h₄ : c₄ ≫ o = o' ≫ c₅) (h₅ : c₁ ≫ c₅ = t) :
    k ≫ o = f ≫ θ ≫ t := by
  subst h₃ h₅
  rw [← cancel_epi e, reassoc_of% hl, h₄, ← reassoc_of% hu]
  simp only [Category.assoc] at hw
  rw [← reassoc_of% hw]

namespace DiscSystem.Comparison

variable {T : DiscSystem.{uZ}} {A : Type uA} [Category.{vA} A] [MonoidalCategory A] {E : Type uE}
  [Category.{vE} E] {E' : Type uF} [Category.{vF} E'] {n : ℕ} {V : Value (conf n) A E}
  {V' : Value T A E'} {O : Ops V} {O' : Ops V'} {φ φ' : Map (conf n) T} {Φ : E ⥤ E'}

/-- Comparisons over equal maps of configurations which agree at the whole discs agree. -/
theorem isoAt_eq_conf (hφ : φ = φ') (κ : Comparison O O' φ Φ) (κ' : Comparison O O' φ' Φ)
    (h : ∀ X, (κ.isoAt (DiscConfiguration.relabel 1) X).hom ≫
        (V'.cast (congrArg (fun ψ => ψ.toMap n (DiscConfiguration.relabel 1)) hφ) rfl).hom =
      (κ'.isoAt (DiscConfiguration.relabel 1) X).hom)
    {r : ℕ} (c : DiscConfiguration r n) (X : Fin r → A) :
    (κ.isoAt c X).hom ≫ (V'.cast (congrArg (fun ψ => ψ.toMap r c) hφ) rfl).hom =
      (κ'.isoAt c X).hom := by
  subst hφ
  have h' := app_eq_conf (κ := κ) (κ' := κ')
    (NatTrans.ext (funext fun Z => (Category.comp_id _).symm.trans (h Z)))
  exact (Category.comp_id _).trans
    (congrArg (fun a => (a.hom.app ⟨c⟩).app X) (congrFun h' r))

/-- A comparison at equal configurations. -/
theorem isoAt_congr {r : ℕ} (κ : Comparison O O' φ Φ) {c c' : DiscConfiguration r n} (h : c = c')
    (X : Fin r → A) (h' : Φ.obj (V.obj c X) = Φ.obj (V.obj c' X)) :
    eqToHom h' ≫ (κ.isoAt c' X).hom =
      (κ.isoAt c X).hom ≫ (V'.cast (congrArg (φ.toMap r) h) rfl).hom := by
  subst h
  simp [Value.cast]

end DiscSystem.Comparison

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop}

namespace DiskFunctor

variable (F : DiskFunctor.{v, u} hC P)

/-- The morphism of the comparison of an identity after a morphism. -/
theorem map_mapId_eq {X Y : {D : C // P D}} {a : X.1 ⟶ X.1} (ha : a = 𝟙 X.1) (g : X.1 ⟶ Y.1)
    {h : X.1 ⟶ Y.1} (hh : a ≫ g = h) (x : F.obj X)
    (e : ((F.map X Y).obj ⟨h⟩).obj x = ((F.map X Y).obj ⟨g⟩).obj x) :
    ((F.map X Y).obj ⟨g⟩).map
        ((eqToIso (congrArg (fun b => (F.map X X).obj ⟨b⟩) ha) ≪≫ F.mapId X).hom.app x) =
      (F.mapComp a g h hh).inv.app x ≫ eqToHom e := by
  subst ha
  obtain rfl : g = h := (Category.id_comp g).symm.trans hh
  rw [← cancel_epi ((F.mapComp (𝟙 X.1) g g hh).hom.app x), Iso.hom_inv_id_app_assoc]
  simpa using F.mapId_comp g x

/-- The comparison of an identity after a composite, before a map. -/
theorem mapComp_mapId_eq {X Y : {D : C // P D}} (g : X.1 ⟶ Y.1) {a : Y.1 ⟶ Y.1} (ha : a = 𝟙 Y.1)
    {h : X.1 ⟶ Y.1} (hh : g ≫ a = h) (x : F.obj X) {z : F.obj Y}
    (f : ((F.map X Y).obj ⟨g⟩).obj x ⟶ z)
    (e : ((F.map X Y).obj ⟨h⟩).obj x = ((F.map X Y).obj ⟨g⟩).obj x) :
    (F.mapComp g a h hh).hom.app x ≫ ((F.map Y Y).obj ⟨a⟩).map f ≫
        (eqToIso (congrArg (fun b => (F.map Y Y).obj ⟨b⟩) ha) ≪≫ F.mapId Y).hom.app z =
      eqToHom e ≫ f := by
  subst ha
  obtain rfl : g = h := (Category.comp_id g).symm.trans hh
  rw [NatTrans.naturality, Functor.id_map, ← Category.assoc]
  simpa using congrArg (· ≫ f) (F.mapComp_id g x)

end DiskFunctor

variable {k : Type w} [CommRing k]
  {F : DiskFunctor.{w, w + 1} hC P} {D : PlaneModel P} {A : Pr.{w, w, w+1} k}
  [MonoidalCategory A.carrier]

namespace PlaneProducts.Transfer

variable {L : F.LinearStructure k} {Q : PlaneProducts F D A.carrier}
  {E : PresentableLinearCategory.{w, w, w + 1} k}
  [BraidedCategory A.carrier] [BalancedBraided A.carrier]
  {M : C} {R : RoundModel.{vC, uC, uY} D M}
  {σ : DiscSystem.Cocone R.system A.carrier E.carrier k} {hQ : Q.IsUniversal L}
  (T : Transfer σ hQ) {q s r : ℕ}

theorem isLinearLeg_cell (c : DiscConfiguration s r) (y : R.system.Y r) :
    L.IsLinearLeg ((F.map (D.obj s) (D.obj r)).obj ⟨D.hom c⟩ ⋙ (orbitLeg σ hQ r).obj ⟨y⟩) :=
  (isLinearLeg_legObj σ hQ ⟨y⟩).map_comp (D.hom c)

/-- The comparisons follow the paths of the families. -/
theorem cell_natural (c : DiscConfiguration s r) {y y' : R.system.Y r}
    (p : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk y') :
    (T.cell c y).hom ≫ (orbitLeg σ hQ s).map ((R.system.preFunctor c).map p) =
      Functor.whiskerLeft _ ((orbitLeg σ hQ r).map p) ≫ (T.cell c y').hom := by
  obtain ⟨δ⟩ := p
  refine hQ.hom_ext (isLinearLeg_cell c y) (isLinearLeg_legObj σ hQ _) fun X => ?_
  exact comp_square_of_eq (T.cell_spec c y X) (T.cell_spec c y' X) (T.compare_natural δ c X)
    (congr_app ((orbitLegIso σ hQ s).inv.naturality ((R.system.preFunctor c).map
      (X := ⟨y⟩) (Y := ⟨y'⟩) (Path.Homotopic.Quotient.mk δ))) X)

/-- The comparisons follow the paths of the configurations. -/
theorem cell_natural_config {c c' : DiscConfiguration s r}
    (p : FundamentalGroupoid.mk c ⟶ FundamentalGroupoid.mk c') (y : R.system.Y r) :
    Functor.whiskerRight ((F.map (D.obj s) (D.obj r)).map
        ((FundamentalGroupoid.map D.hom).map p)) ((orbitLeg σ hQ r).obj ⟨y⟩) ≫ (T.cell c' y).hom =
      (T.cell c y).hom ≫ (orbitLeg σ hQ s).map
        ((FundamentalGroupoid.map ((R.system.orbitMap y).toMap s)).map p) := by
  obtain ⟨δ⟩ := p
  refine hQ.hom_ext (isLinearLeg_cell c y) (isLinearLeg_legObj σ hQ _) fun X => ?_
  exact (comp_square_of_eq (T.cell_spec c y X) (T.cell_spec c' y X)
    (congr_app (((T.compare y).app s).hom.naturality (X := ⟨c⟩) (Y := ⟨c'⟩)
      (Path.Homotopic.Quotient.mk δ)) X).symm
    (congr_app ((orbitLegIso σ hQ s).inv.naturality
      ((FundamentalGroupoid.map ((R.system.orbitMap y).toMap s)).map (X := ⟨c⟩) (Y := ⟨c'⟩)
        (Path.Homotopic.Quotient.mk δ))) X)).symm

/-- The values at equal families before the linear functors. -/
theorem cast_legIso_inv {x x' : R.system.Y s} (h : x = x') (X : Fin s → A.carrier) :
    (σ.value.cast h rfl).hom ≫ ((orbitLegIso σ hQ s).inv.app ⟨x'⟩).app X =
      ((orbitLegIso σ hQ s).inv.app ⟨x⟩).app X ≫
        ((orbitLeg σ hQ s).map (eqToHom (congrArg FundamentalGroupoid.mk h))).app
          ((Q.mult s).obj X) := by
  subst h
  simp [DiscSystem.Value.cast]

/-- Casts along equalities of families compose. -/
theorem cast_comp {x x' x'' : R.system.Y s} (h : x = x') (h' : x' = x'') (X : Fin s → A.carrier) :
    (σ.value.cast h rfl).hom ≫ (σ.value.cast h' rfl).hom =
      (σ.value.cast (X := X) (h.trans h') rfl).hom := by
  subst h h'
  simp [DiscSystem.Value.cast]

/-- The linear functors of smaller discs inside smaller discs. -/
theorem cell_comp (e : DiscConfiguration q s) (d : DiscConfiguration s r)
    {c : DiscConfiguration q r} (h : compConfig e d = c) (y : R.system.Y r)
    (x : F.obj (D.obj q)) :
    (T.cell c y).hom.app x ≫ ((orbitLeg σ hQ q).map (eqToHom (congrArg FundamentalGroupoid.mk
        ((congrArg (fun c' => R.system.pre c' y) h.symm).trans
          (R.system.pre_pre e d y).symm)))).app x =
      ((orbitLeg σ hQ r).obj ⟨y⟩).map ((F.mapComp (D.hom e) (D.hom d) (D.hom c)
          ((D.hom_comp e d).trans (congrArg D.hom h))).hom.app x) ≫
        (T.cell d y).hom.app (((F.map (D.obj q) (D.obj s)).obj ⟨D.hom e⟩).obj x) ≫
          (T.cell e (R.system.pre d y)).hom.app x := by
  subst h
  let Λ := (orbitLeg σ hQ r).obj ⟨y⟩
  let m : ∀ (a : DiscConfiguration q s),
      (F.map (D.obj q) (D.obj r)).obj ⟨D.hom (compConfig a d)⟩ ≅
        (F.map (D.obj q) (D.obj s)).obj ⟨D.hom a⟩ ⋙
          (F.map (D.obj s) (D.obj r)).obj ⟨D.hom d⟩ :=
    fun a => F.mapComp (D.hom a) (D.hom d) (D.hom (compConfig a d)) (D.hom_comp a d)
  suffices H : (T.cell (compConfig e d) y).hom ≫ (orbitLeg σ hQ q).map (eqToHom
      (congrArg FundamentalGroupoid.mk (R.system.pre_pre e d y).symm)) =
      Functor.whiskerRight (m e).hom Λ ≫ (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft _ (T.cell d y).hom ≫ (T.cell e (R.system.pre d y)).hom from
    (congr_app H x).trans (congrArg (_ ≫ ·) (Category.id_comp _))
  refine hQ.hom_ext (isLinearLeg_cell _ y) (isLinearLeg_legObj σ hQ _) fun X => ?_
  let κ₁ := (T.compare (R.system.pre d y)).changeFunctor (T.cell d y)
  let κ₂ := (Q.orbitComparison (RoundModel.self D r) (F.tautCocone (D.obj r)) d).comp (T.compare y)
  have hone : compConfig (DiscConfiguration.relabel (1 : Equiv.Perm (Fin s))) d = d :=
    relabel_one_compConfig d
  have key := DiscSystem.Comparison.isoAt_eq_conf (DiscSystem.orbitMap_comp d y) κ₂ κ₁ ?_ e X
  · have hi : Λ.map ((m e).hom.app ((Q.mult q).obj X)) ≫ Λ.map ((m e).inv.app _) = 𝟙 _ :=
      (Λ.map_comp _ _).symm.trans
        ((congrArg Λ.map ((m e).hom_inv_id_app _)).trans (Λ.map_id _))
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (Category.id_comp _).symm)
    exact cell_rearrange hi (Category.comp_id _) (T.cell_spec _ y X)
      (cast_legIso_inv _ X) (T.cell_spec e (R.system.pre d y) X) key
  · intro Z
    have he : ((F.map (D.obj s) (D.obj r)).obj
        ⟨D.hom (compConfig (DiscConfiguration.relabel 1) d)⟩).obj ((Q.mult s).obj Z) =
          ((F.map (D.obj s) (D.obj r)).obj ⟨D.hom d⟩).obj ((Q.mult s).obj Z) :=
      congrArg (fun a => ((F.map _ _).obj ⟨D.hom a⟩).obj ((Q.mult s).obj Z)) hone
    refine whole_rearrange ((T.cell d y).hom.naturality
      ((wholeMapIso F D s).hom.app ((Q.mult s).obj Z))).symm
      ((congrArg Λ.map (F.map_mapId_eq (D.hom_one s) (D.hom d) (D.hom_comp _ d) _ he)).trans
        ((Λ.map_comp _ _).trans (congrArg (_ ≫ ·) (eqToHom_map _ _))))
      (T.cell_spec d y Z)
      (congr_app ((orbitLegIso σ hQ s).inv_hom_id_app ⟨R.system.pre d y⟩) Z)
      ((T.compare y).isoAt_congr hone Z (congrArg Λ.obj he)) ?_
      ((congr_app (T.isNormalised (R.system.pre d y)) Z).trans
        (wholeIso_app σ hQ (R.system.pre d y) Z))
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (cast_comp _ _ Z)

/-- Equal families before an operation. -/
theorem cast_op (c : DiscConfiguration s r) {X : Fin s → A.carrier} {Y : Fin r → A.carrier}
    (o : ∀ z : R.system.Y r, σ.value.obj (R.system.pre c z) X ⟶ σ.value.obj z Y)
    {z z' : R.system.Y r} (h : z = z') :
    (σ.value.cast (congrArg (R.system.pre c) h) rfl).hom ≫ o z' =
      o z ≫ (σ.value.cast h rfl).hom := by
  subst h
  simp [DiscSystem.Value.cast]

/-- An operation, known where the discs are whole, at any family. -/
theorem cell_op (c : DiscConfiguration s r) (y : R.system.Y r) {X : Fin s → A.carrier}
    {Y : Fin r → A.carrier}
    (f : ((F.map (D.obj s) (D.obj r)).obj ⟨D.hom c⟩).obj ((Q.mult s).obj X) ⟶ (Q.mult r).obj Y)
    (o : ∀ z : R.system.Y r, σ.value.obj (R.system.pre c z) X ⟶ σ.value.obj z Y)
    (h : ((orbitLeg σ hQ r).obj ⟨y⟩).map
          ((F.mapComp (D.hom c) (D.hom (DiscConfiguration.relabel (1 : Equiv.Perm (Fin r))))
              (D.hom (compConfig c (DiscConfiguration.relabel 1))) (D.hom_comp _ _)).hom.app
                ((Q.mult s).obj X) ≫
            ((F.map (D.obj r) (D.obj r)).obj
              ⟨D.hom (DiscConfiguration.relabel (1 : Equiv.Perm (Fin r)))⟩).map f) ≫
          (((T.compare y).app r).hom.app ⟨DiscConfiguration.relabel 1⟩).app Y =
        (((T.compare y).app s).hom.app ⟨compConfig c (DiscConfiguration.relabel 1)⟩).app X ≫
          (σ.value.cast ((R.system.orbitMap y).toMap_pre c (DiscConfiguration.relabel 1)) rfl).hom ≫
            o (R.system.pre (DiscConfiguration.relabel 1) y)) :
    (T.cell c y).hom.app ((Q.mult s).obj X) ≫ ((orbitLegIso σ hQ s).hom.app
        ⟨R.system.pre c y⟩).app X ≫ o y =
      ((orbitLeg σ hQ r).obj ⟨y⟩).map f ≫ ((orbitLegIso σ hQ r).hom.app ⟨y⟩).app Y := by
  let Λ := (orbitLeg σ hQ r).obj ⟨y⟩
  have hw : compConfig c (DiscConfiguration.relabel (1 : Equiv.Perm (Fin r))) = c :=
    compConfig_relabel_one c
  have he : ((F.map (D.obj s) (D.obj r)).obj
      ⟨D.hom (compConfig c (DiscConfiguration.relabel 1))⟩).obj ((Q.mult s).obj X) =
        ((F.map (D.obj s) (D.obj r)).obj ⟨D.hom c⟩).obj ((Q.mult s).obj X) :=
    congrArg (fun a => ((F.map _ _).obj ⟨D.hom a⟩).obj ((Q.mult s).obj X)) hw
  rw [congr_app (T.isNormalised y) Y, wholeIso_app σ hQ y Y, Functor.map_comp] at h
  have hu := (Λ.map_comp _ _).symm.trans ((congrArg Λ.map (F.mapComp_mapId_eq (D.hom c)
    (D.hom_one r) (D.hom_comp _ _) _ f he)).trans ((Λ.map_comp _ _).trans
      (congrArg (· ≫ _) (eqToHom_map _ _))))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans
    ((op_rearrange h ((congrArg (_ ≫ ·) (Λ.map_comp _ _).symm).trans hu)
      ((T.compare y).isoAt_congr hw X (congrArg Λ.obj he)) (cast_comp _ _ X)
      (cast_op c o (R.system.pre_one y)) (cast_comp _ _ Y)).trans ?_))
  · exact ((congrArg (· ≫ _) (T.cell_spec c y X)).trans (Category.assoc _ _ _)).trans
      ((congrArg (_ ≫ ·) (congr_app ((orbitLegIso σ hQ s).inv_hom_id_app _) X)).trans
        (Category.comp_id _))
  · exact congrArg (_ ≫ ·) (Category.comp_id _)

/-- Renumbering at a family. -/
theorem cell_relabel (τ : Equiv.Perm (Fin r)) (y : R.system.Y r) (X : Fin r → A.carrier) :
    (T.cell (DiscConfiguration.relabel τ) y).hom.app ((Q.mult r).obj (X ∘ τ)) ≫
        ((orbitLegIso σ hQ r).hom.app ⟨R.system.pre (DiscConfiguration.relabel τ) y⟩).app (X ∘ τ) ≫
          (σ.ops.relabelAt τ y X).hom =
      ((orbitLeg σ hQ r).obj ⟨y⟩).map ((Q.relabel τ).hom.app X) ≫
        ((orbitLegIso σ hQ r).hom.app ⟨y⟩).app X :=
  T.cell_op _ y _ (fun z => (σ.ops.relabelAt τ z X).hom)
    ((T.compare y).relabel_comm τ (DiscConfiguration.relabel 1) X)

/-- Splitting at a family. -/
theorem cell_pair (y : R.system.Y (r + 1)) (X : Fin (r + 2) → A.carrier) :
    (T.cell (DiscConfiguration.pair r) y).hom.app ((Q.mult (r + 2)).obj X) ≫
        ((orbitLegIso σ hQ (r + 2)).hom.app
          ⟨R.system.pre (DiscConfiguration.pair r) y⟩).app X ≫ (σ.ops.fuseAt y X).hom =
      ((orbitLeg σ hQ (r + 1)).obj ⟨y⟩).map ((Q.fuse r).hom.app X) ≫
        ((orbitLegIso σ hQ (r + 1)).hom.app ⟨y⟩).app ((DiscTuple.merge A.carrier r).obj X) :=
  T.cell_op _ y _ (fun z => (σ.ops.fuseAt z X).hom)
    ((T.compare y).fuse_comm (DiscConfiguration.relabel 1) X)

/-- Forgetting at a family. -/
theorem cell_drop (y : R.system.Y (r + 1)) (X : Fin r → A.carrier) :
    (T.cell (DiscConfiguration.drop r) y).hom.app ((Q.mult r).obj X) ≫
        ((orbitLegIso σ hQ r).hom.app ⟨R.system.pre (DiscConfiguration.drop r) y⟩).app X ≫
          (σ.ops.unitAt y X).hom =
      ((orbitLeg σ hQ (r + 1)).obj ⟨y⟩).map ((Q.unit r).hom.app X) ≫
        ((orbitLegIso σ hQ (r + 1)).hom.app ⟨y⟩).app (Fin.cons (𝟙_ A.carrier) X) :=
  T.cell_op _ y _ (fun z => (σ.ops.unitAt z X).hom)
    ((T.compare y).unit_comm (DiscConfiguration.relabel 1) X)

end PlaneProducts.Transfer

end FactorizationHomology.Bridge

end
