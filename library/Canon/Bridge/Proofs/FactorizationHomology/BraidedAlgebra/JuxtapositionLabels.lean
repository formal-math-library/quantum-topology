/-
Coordinates read in the values inside one disc, along a change of labels.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Juxtaposition
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.LabelChange
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Comparisons

/-!
# Coordinates along a change of labels

Let a monoidal functor of labels compare the values inside one disc, after a functor, with those
of a cocone of the half plane, after a functor. Then a coordinate at the images of labels is the
value inside one disc, naturally in the labels and along paths of configurations; renumbering,
splitting and forgetting are read as the same operations inside one disc, or as casts away from
the disc concerned.

## Main definitions

* `HalfPlane.readAt`: a coordinate read as the value inside one disc.

## Main results

* `readAt_renumberAt`, `readAt_natural`, `readAt_map`, `readAt_relabel`, `readAt_fuse`,
  `readAt_fuse_of_ne`, `readAt_unit`, `readAt_unit_of_ne`.
-/

open CategoryTheory MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge

universe w uT uA vA uB vB uE vE uC vC uF vF uG vG uH vH

/-- Two squares sharing a composite of renumberings. -/
theorem comp_eq_of_read {C C₁ : Type*} [Category C] [Category C₁] {Y : C ⥤ C₁} [Y.Faithful]
    {a b : C₁} {p q p' q' : C} {f : a ⟶ b} (r : a ≅ Y.obj p) (r' : b ≅ Y.obj q)
    {t : p ⟶ q} (ht : f ≫ r'.hom = r.hom ≫ Y.map t) (ρ : p ≅ p') (ρ' : q ≅ q')
    (s : a ≅ Y.obj p') (s' : b ≅ Y.obj q') (hs : r.hom ≫ Y.map ρ.hom = s.hom)
    (hs' : r'.hom ≫ Y.map ρ'.hom = s'.hom) {g : p' ⟶ q'} (h : f ≫ s'.hom = s.hom ≫ Y.map g) :
    t ≫ ρ'.hom = ρ.hom ≫ g := by
  refine Y.map_injective ((cancel_epi r.hom).1 ?_)
  rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← ht, Category.assoc, hs', h,
    reassoc_of% hs]

/-- A square read after isomorphisms. -/
theorem read_square {C : Type*} [Category C] {a b c c' e e' : C} {f : a ⟶ b} {j : a ≅ c}
    {j' : b ≅ c'} {g : c ⟶ c'} {l : e ≅ c} {l' : e' ≅ c'} {h : e ⟶ e'}
    (e₁ : f ≫ j'.hom = j.hom ≫ g) (e₂ : g ≫ l'.inv = l.inv ≫ h) :
    f ≫ (j' ≪≫ l'.symm).hom = (j ≪≫ l.symm).hom ≫ h := by
  simp [reassoc_of% e₁, e₂]

/-- Two squares under a functor, one after the other. -/
theorem map_comp_square {C C₁ : Type*} [Category C] [Category C₁] (G : C ⥤ C₁) {a b c : C}
    {a' b' c' : C₁} {p : a ⟶ b} {q : b ⟶ c} {j₀ : G.obj a ⟶ a'} {j : G.obj b ⟶ b'}
    {j' : G.obj c ⟶ c'} {g₁ : a' ⟶ b'} {g₂ : b' ⟶ c'} (e₁ : G.map p ≫ j = j₀ ≫ g₁)
    (e₂ : G.map q ≫ j' = j ≫ g₂) : G.map (p ≫ q) ≫ j' = j₀ ≫ g₁ ≫ g₂ := by
  rw [Functor.map_comp, Category.assoc, e₂, reassoc_of% e₁]

namespace DiscSystem.LabelComparison

variable {S : DiscSystem.{uT}} {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  {B : Type uB} [Category.{vB} B] [MonoidalCategory B] {E : Type uE} [Category.{vE} E]
  {V : Value S A E} {V' : Value S B E} {O : Ops V} {O' : Ops V'} {F : A ⥤ B} [F.Monoidal]
  (lam : LabelComparison O O' F) {r : ℕ}

/-- The isomorphism of values at one family. -/
abbrev isoAt (e : S.Y r) (X : Fin r → A) : V.obj e X ≅ V'.obj e ((piMap F r).obj X) :=
  ((lam.app r).app ⟨e⟩).app X

/-- The merged tuple of images. -/
def mergeImages (X : Fin (r + 2) → A) :
    (DiscTuple.merge B r).obj ((piMap F _).obj X) ≅
      (piMap F _).obj ((DiscTuple.merge A r).obj X) :=
  Pi.isoMk (Fin.cases (Functor.Monoidal.μIso F _ _) fun _ => Iso.refl _)

/-- The tuple of images with the unit in front. -/
def addUnitImages (X : Fin r → A) :
    (DiscTuple.addUnit B r).obj ((piMap F _).obj X) ≅
      (piMap F _).obj ((DiscTuple.addUnit A r).obj X) :=
  Pi.isoMk (Fin.cases (Functor.Monoidal.εIso F) fun _ => Iso.refl _)

theorem merge_comp_mergeImages (X : Fin (r + 2) → A) :
    TupleHom.merge (F := F) (X := X) (𝟙 ((piMap F _).obj X)) ≫ (mergeImages X).hom = 𝟙 _ := by
  funext m
  induction m using Fin.cases with
  | zero =>
    show (Functor.OplaxMonoidal.δ F _ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ Functor.LaxMonoidal.μ F _ _ = 𝟙 _
    simp
  | succ m => exact Category.id_comp _

theorem addUnit_comp_addUnitImages (X : Fin r → A) :
    TupleHom.addUnit (F := F) (X := X) (𝟙 ((piMap F _).obj X)) ≫ (addUnitImages X).hom = 𝟙 _ := by
  funext m
  induction m using Fin.cases with
  | zero => exact Functor.Monoidal.η_ε F
  | succ m => exact Category.id_comp _

/-- A splitting at images is that of the values. -/
theorem fuseAt_isoAt (e : S.Y (r + 1)) (X : Fin (r + 2) → A) :
    (O'.fuseAt e ((piMap F _).obj X)).hom ≫ ((V' (r + 1)).obj ⟨e⟩).map (mergeImages X).hom ≫
        (lam.isoAt e ((DiscTuple.merge A r).obj X)).inv =
      (lam.isoAt (S.pre (DiscConfiguration.pair r) e) X).inv ≫ (O.fuseAt e X).hom := by
  rw [Iso.eq_inv_comp]
  refine ((reassoc_of% (lam.fuse_comm e X)) _).symm.trans ?_
  rw [← Functor.map_comp_assoc, merge_comp_mergeImages, CategoryTheory.Functor.map_id,
    Category.id_comp]
  exact (_ ≫= (lam.isoAt e _).hom_inv_id).trans (Category.comp_id _)

/-- A forgetting at images is that of the values. -/
theorem unitAt_isoAt (e : S.Y (r + 1)) (X : Fin r → A) :
    (O'.unitAt e ((piMap F _).obj X)).hom ≫ ((V' (r + 1)).obj ⟨e⟩).map (addUnitImages X).hom ≫
        (lam.isoAt e ((DiscTuple.addUnit A r).obj X)).inv =
      (lam.isoAt (S.pre (DiscConfiguration.drop r) e) X).inv ≫ (O.unitAt e X).hom := by
  refine (Iso.eq_inv_comp _).2 ?_
  refine ((reassoc_of% (lam.unit_comm e X)) _).symm.trans ?_
  refine (_ ≫= _ ≫= (((V' (r + 1)).obj ⟨e⟩).map_comp_assoc _ _ _).symm).trans ?_
  rw [addUnit_comp_addUnitImages]
  refine (_ ≫= _ ≫= ((congrArg (· ≫ _) (((V' (r + 1)).obj ⟨e⟩).map_id _)).trans
    (Category.id_comp _))).trans ?_
  exact (_ ≫= (lam.isoAt e _).hom_inv_id).trans (Category.comp_id _)

end DiscSystem.LabelComparison

namespace HalfPlane

open DiscSystem.LabelComparison

variable {k : Type w} [CommRing k] {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  {B : Type uB} [Category.{vB} B] [MonoidalCategory B] [BraidedCategory B] [BalancedBraided B]
  [Preadditive B] [Linear k B] {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {σ : DiscCocone k B E orientation} {C₁ : Type uC} [Category.{vC} C₁]
  {E₁ : Type uF} [Category.{vF} E₁] {Y₁ : C₁ ⥤ E₁} {G : E ⥤ E₁}
  {w₁ : DiscSystem.Value (DiscSystem.conf 1) A C₁} {O₁ : DiscSystem.Ops w₁}
  {F : A ⥤ B} [F.Monoidal]
  (lam : DiscSystem.LabelComparison (O₁.postcomp Y₁) ((wholeCocone σ).ops.postcomp G) F)
  {m n r : ℕ}

/-- A coordinate read as the value inside one disc. -/
def readAt (d : DiscConfiguration r n) {i : Fin n}
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (X : Fin r → A) :
    G.obj (((coordValue σ n r).obj ⟨d⟩).obj ((DiscSystem.piMap F r).obj X) i) ≅
      Y₁.obj (w₁.obj (subConfig d ν) fun a => X (ν a).1) :=
  coordTo ((wholeCocone σ).ops.postcompComparison G) d ν ((DiscSystem.piMap F r).obj X) ≪≫
    (lam.isoAt (subConfig d ν) fun a => X (ν a).1).symm

/-- A comparison after the functor commutes with a cast. -/
theorem cast_isoAt_map {c c' : DiscConfiguration m 1} {Z Z' : Fin m → A} (hc : c = c')
    (hZ : Z = Z') (hZ' : (DiscSystem.piMap F m).obj Z = (DiscSystem.piMap F m).obj Z') :
    (((wholeCocone σ).value.postcomp G).cast hc hZ').hom ≫ (lam.isoAt c' Z').inv =
      (lam.isoAt c Z).inv ≫ Y₁.map (w₁.cast hc hZ).hom := by
  subst hc hZ
  simp [DiscSystem.Value.cast]
  exact (Category.comp_id _).symm

/-- A coordinate read at a changed numbering. -/
theorem readAt_renumberAt (d : DiscConfiguration r n) {i : Fin n}
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (X : Fin r → A) :
    (readAt lam d (numbering _) X).hom ≫ Y₁.map (renumberAt O₁ d ν X).hom =
      (readAt lam d ν X).hom := by
  obtain rfl : m = Nat.card (Fibre (Mor.ofConfig d).index i) :=
    Fin.equiv_iff_eq.1 ⟨ν.trans (numbering _).symm⟩
  have h := coordTo_renumberAt ((wholeCocone σ).ops.postcompComparison G) d ν
    ((DiscSystem.piMap F r).obj X)
  refine (Category.assoc _ _ _).trans
    (Eq.trans (whisker_eq _ ?_) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)))
  rw [renumberAt_eq, renumberAt_eq]
  let π := (numbering (Fibre (Mor.ofConfig d).index i)).trans ν.symm
  let Z : Fin _ → A := fun a => X (ν a).1
  have hr : (((wholeCocone σ).ops.postcomp G).relabelAt π (subConfig d ν)
        ((DiscSystem.piMap F _).obj Z)).hom ≫ (lam.isoAt (subConfig d ν) Z).inv =
      (lam.isoAt _ (Z ∘ π)).inv ≫ Y₁.map (O₁.relabelAt π (subConfig d ν) Z).hom :=
    ((Iso.eq_inv_comp _).2 ((Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2
      (lam.relabel_comm π (subConfig d ν) Z).symm)))
  refine (whisker_eq _ (Y₁.map_comp _ _)).trans ?_
  exact ((Category.assoc _ _ _).trans ((whisker_eq _ hr).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (cast_isoAt_map lam _
      (label_renumber d (numbering _) ν X) _)).trans (Category.assoc _ _ _))))).symm

/-- Coordinates read inside one disc are natural in the labels. -/
theorem readAt_natural (d : DiscConfiguration r n) {i : Fin n}
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) {X Y : Fin r → A} (φ : X ⟶ Y) :
    G.map (((coordValue σ n r).obj ⟨d⟩).map ((DiscSystem.piMap F r).map φ) i) ≫
        (readAt lam d ν Y).hom =
      (readAt lam d ν X).hom ≫
        Y₁.map (((w₁ m).obj ⟨subConfig d ν⟩).map fun a => φ (ν a).1) := by
  exact read_square (coordTo_natural ((wholeCocone σ).ops.postcompComparison G) d ν
    ((DiscSystem.piMap F r).map φ))
      (((lam.app m).inv.app ⟨subConfig d ν⟩).naturality fun a => φ (ν a).1)

/-- Coordinates read inside one disc along paths. -/
theorem readAt_map {d d' : DiscConfiguration r n} (P : Path d d') {i : Fin n}
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (ν' : Fin m ≃ Fibre (Mor.ofConfig d').index i)
    (hν : ∀ a, (ν a).1 = (ν' a).1) (X : Fin r → A) :
    G.map (((coordValue σ n r).map (X := ⟨d⟩) (Y := ⟨d'⟩)
        (Path.Homotopic.Quotient.mk P)).app ((DiscSystem.piMap F r).obj X) i) ≫
        (readAt lam d' ν' X).hom =
      (readAt lam d ν X).hom ≫
        Y₁.map ((w₁.transport (subPath P ν ν' hν) fun a => X (ν a).1).hom ≫
          (w₁.cast rfl (funext fun a => congrArg X (hν a))).hom) := by
  refine read_square (coordTo_map ((wholeCocone σ).ops.postcompComparison G) P ν ν' hν
    ((DiscSystem.piMap F r).obj X)) ((Category.assoc _ _ _).trans ?_)
  have ht := congr_app ((lam.app m).inv.naturality (X := ⟨subConfig d ν⟩) (Y := ⟨subConfig d' ν'⟩)
    (Path.Homotopic.Quotient.mk (subPath P ν ν' hν))) fun a => X (ν a).1
  rw [Functor.map_comp]
  refine (whisker_eq _ (cast_isoAt_map lam rfl (funext fun a => congrArg X (hν a))
    (funext fun a => congrArg (fun j => F.obj (X j)) (hν a)))).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ht).trans (Category.assoc _ _ _))

/-- Coordinates read inside one disc, renumbered. -/
theorem readAt_relabel (τ : Equiv.Perm (Fin r)) (d : DiscConfiguration r n) {i : Fin n}
    (μ : Fin m ≃ Fibre (Mor.ofConfig (compConfig (DiscConfiguration.relabel τ) d)).index i)
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (h : ∀ a, τ (μ a).1 = (ν a).1)
    (X : Fin r → A) :
    G.map (((coordOps σ n).relabelAt τ d ((DiscSystem.piMap F r).obj X)).hom i) ≫
        (readAt lam d ν X).hom =
      (readAt lam (compConfig (DiscConfiguration.relabel τ) d) μ (X ∘ τ)).hom ≫
        Y₁.map (w₁.cast (subConfig_relabel τ d μ ν h)
          (funext fun a => congrArg X (h a))).hom := by
  exact read_square (coordTo_relabel ((wholeCocone σ).ops.postcompComparison G) τ d μ ν h
    ((DiscSystem.piMap F r).obj X) (funext fun a => congrArg (fun j => F.obj (X j)) (h a)))
      (cast_isoAt_map lam _ _ _)

/-- In the disc of the split disc, splitting is read as splitting. -/
theorem readAt_fuse (d : DiscConfiguration (r + 1) n) {i : Fin n}
    (h : (Mor.ofConfig d).index 0 = some i) {s : ℕ}
    (ν : Fin s ≃ {j : Fin r // (Mor.ofConfig d).index j.succ = some i}) (X : Fin (r + 2) → A)
    (hX : (DiscTuple.merge A s).obj
        (fun a => X (pairNumbering r (Mor.ofConfig d).index i h ν a).1) =
      fun a => (DiscTuple.merge A r).obj X (firstNumbering r (Mor.ofConfig d).index i h ν a).1) :
    G.map (((coordOps σ n).fuseAt d ((DiscSystem.piMap F _).obj X)).hom i ≫
        ((coordValue σ n (r + 1)).obj ⟨d⟩).map (mergeImages X).hom i) ≫
        (readAt lam d (firstNumbering r (Mor.ofConfig d).index i h ν)
          ((DiscTuple.merge A r).obj X)).hom =
      (readAt lam (compConfig (DiscConfiguration.pair r) d)
          (pairNumbering r (Mor.ofConfig d).index i h ν) X).hom ≫
        Y₁.map ((w₁.cast (subConfig_pair d h ν) rfl).hom ≫
          (O₁.fuseAt (subConfig d (firstNumbering r (Mor.ofConfig d).index i h ν))
            fun a => X (pairNumbering r (Mor.ofConfig d).index i h ν a).1).hom ≫
          (w₁.cast rfl hX).hom) := by
  let κ := (wholeCocone σ).ops.postcompComparison G
  let ν₁ := firstNumbering r (Mor.ofConfig d).index i h ν
  let ν₂ := pairNumbering r (Mor.ofConfig d).index i h ν
  let c := subConfig d ν₁
  let Y : Fin (s + 2) → A := fun a => X (ν₂ a).1
  let FX := (DiscSystem.piMap F (r + 2)).obj X
  have hX' : (DiscTuple.merge B s).obj ((DiscSystem.piMap F (s + 2)).obj Y) =
      fun a => (DiscTuple.merge B r).obj FX (ν₁ a).1 := funext (Fin.cases rfl fun _ => rfl)
  have tail : ∀ (Z : Fin (s + 1) → A) (hZ : (DiscTuple.merge A s).obj Y = Z)
      (Z' : Fin (s + 1) → B)
      (hZ' : (DiscTuple.merge B s).obj ((DiscSystem.piMap F (s + 2)).obj Y) = Z')
      (u : Z' ⟶ (DiscSystem.piMap F (s + 1)).obj Z),
      (∀ a, eqToHom (congrFun hZ' a) ≫ u a =
        (mergeImages Y).hom a ≫ eqToHom (congrArg F.obj (congrFun hZ a))) →
      (((wholeCocone σ).value.postcomp G).cast (e := c) rfl hZ').hom ≫
          ((((wholeCocone σ).value.postcomp G) (s + 1)).obj ⟨c⟩).map u ≫ (lam.isoAt c Z).inv =
        ((((wholeCocone σ).value.postcomp G) (s + 1)).obj ⟨c⟩).map (mergeImages Y).hom ≫
          (lam.isoAt c _).inv ≫ Y₁.map (w₁.cast (e := c) rfl hZ).hom := by
    rintro Z rfl Z' rfl u hu
    obtain rfl : u = (mergeImages Y).hom :=
      funext fun a => (Category.id_comp _).symm.trans ((hu a).trans (Category.comp_id _))
    simp [DiscSystem.Value.cast]
    exact whisker_eq _ (Category.comp_id _).symm
  refine read_square (map_comp_square G (coordTo_fuse κ d h ν FX hX')
    (coordTo_natural κ d ν₁ (mergeImages X).hom)) ?_
  simp only [Category.assoc]
  refine (whisker_eq _ (whisker_eq _ (tail _ hX _ hX' _ (Fin.cases ?_ fun a => ?_)))).trans ?_
  rotate_left
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  rw [Functor.map_comp, Functor.map_comp]
  refine (whisker_eq _ (((reassoc_of% (fuseAt_isoAt lam c Y)) _))).trans ?_
  exact (reassoc_of% (cast_isoAt_map lam (subConfig_pair d h ν) rfl rfl)) _

/-- Away from the disc of the split disc, splitting is read as a cast. -/
theorem readAt_fuse_of_ne (d : DiscConfiguration (r + 1) n) {i : Fin n}
    (h : ¬(Mor.ofConfig d).index 0 = some i)
    (μ : Fin m ≃ Fibre (Mor.ofConfig (compConfig (DiscConfiguration.pair r) d)).index i)
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (hμ : ∀ a, (μ a).1 = (ν a).1.succ)
    (X : Fin (r + 2) → A)
    (hX : (fun a => X (μ a).1) = fun a => (DiscTuple.merge A r).obj X (ν a).1) :
    G.map (((coordOps σ n).fuseAt d ((DiscSystem.piMap F _).obj X)).hom i ≫
        ((coordValue σ n (r + 1)).obj ⟨d⟩).map (mergeImages X).hom i) ≫
        (readAt lam d ν ((DiscTuple.merge A r).obj X)).hom =
      (readAt lam (compConfig (DiscConfiguration.pair r) d) μ X).hom ≫
        Y₁.map (w₁.cast (subConfig_pair_of_ne d μ ν h hμ) hX).hom := by
  let κ := (wholeCocone σ).ops.postcompComparison G
  let FX := (DiscSystem.piMap F (r + 2)).obj X
  have h₀ : ∀ a, ∃ j : Fin r, (ν a).1 = j.succ := fun a =>
    Fin.exists_succ_eq.2 (fun e => h (e ▸ (ν a).2)) |>.imp fun _ => Eq.symm
  have hX' : (fun a => FX (μ a).1) = fun a => (DiscTuple.merge B r).obj FX (ν a).1 :=
    funext fun a => by
      obtain ⟨j, hj⟩ := h₀ a
      rw [hμ a, hj]
      rfl
  have tail : ∀ (c c' : DiscConfiguration m 1) (hc : c = c') (Z Z' : Fin m → A) (hZ : Z = Z')
      (W : Fin m → B) (hW : (DiscSystem.piMap F m).obj Z = W)
      (u : W ⟶ (DiscSystem.piMap F m).obj Z'),
      (∀ a, eqToHom (congrFun hW a) ≫ u a = eqToHom (congrArg F.obj (congrFun hZ a))) →
      (((wholeCocone σ).value.postcomp G).cast hc hW).hom ≫
          ((((wholeCocone σ).value.postcomp G) m).obj ⟨c'⟩).map u ≫ (lam.isoAt c' Z').inv =
        (lam.isoAt c Z).inv ≫ Y₁.map (w₁.cast hc hZ).hom := by
    rintro c _ rfl Z _ rfl _ rfl u hu
    obtain rfl : u = 𝟙 _ := funext fun a => (Category.id_comp _).symm.trans (hu a)
    simp [DiscSystem.Value.cast]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  refine read_square (map_comp_square G (coordTo_fuse_of_ne κ d h μ ν hμ FX hX')
    (coordTo_natural κ d ν (mergeImages X).hom)) ((Category.assoc _ _ _).trans ?_)
  refine tail _ _ _ _ _ hX _ hX' _ fun a => ?_
  have key : ∀ (p : Fin (r + 1)) (j : Fin r), p = j.succ → ∀ {b : B}
      (e : b = (DiscTuple.merge B r).obj FX p) (e' : b = F.obj ((DiscTuple.merge A r).obj X p)),
      eqToHom e ≫ (mergeImages X).hom p = eqToHom e' := by
    rintro p j rfl b rfl e'
    simp [mergeImages]
    rfl
  obtain ⟨j, hj⟩ := h₀ a
  exact key _ j hj _ _

/-- In the disc of the forgotten disc, forgetting is read as forgetting. -/
theorem readAt_unit (d : DiscConfiguration (r + 1) n) {i : Fin n}
    (h : (Mor.ofConfig d).index 0 = some i) {s : ℕ}
    (ν : Fin s ≃ {j : Fin r // (Mor.ofConfig d).index j.succ = some i}) (X : Fin r → A)
    (hX : (DiscTuple.addUnit A s).obj
        (fun a => X (dropNumbering r (Mor.ofConfig d).index i ν a).1) =
      fun a => (DiscTuple.addUnit A r).obj X (firstNumbering r (Mor.ofConfig d).index i h ν a).1) :
    G.map (((coordOps σ n).unitAt d ((DiscSystem.piMap F _).obj X)).hom i ≫
        ((coordValue σ n (r + 1)).obj ⟨d⟩).map (addUnitImages X).hom i) ≫
        (readAt lam d (firstNumbering r (Mor.ofConfig d).index i h ν)
          ((DiscTuple.addUnit A r).obj X)).hom =
      (readAt lam (compConfig (DiscConfiguration.drop r) d)
          (dropNumbering r (Mor.ofConfig d).index i ν) X).hom ≫
        Y₁.map ((w₁.cast (subConfig_drop d h ν) rfl).hom ≫
          (O₁.unitAt (subConfig d (firstNumbering r (Mor.ofConfig d).index i h ν))
            fun a => X (dropNumbering r (Mor.ofConfig d).index i ν a).1).hom ≫
          (w₁.cast rfl hX).hom) := by
  let κ := (wholeCocone σ).ops.postcompComparison G
  let ν₁ := firstNumbering r (Mor.ofConfig d).index i h ν
  let c := subConfig d ν₁
  let Y : Fin s → A := fun a => X (dropNumbering r (Mor.ofConfig d).index i ν a).1
  let FX := (DiscSystem.piMap F r).obj X
  have hX' : (DiscTuple.addUnit B s).obj ((DiscSystem.piMap F s).obj Y) =
      fun a => (DiscTuple.addUnit B r).obj FX (ν₁ a).1 := funext (Fin.cases rfl fun _ => rfl)
  have tail : ∀ (Z : Fin (s + 1) → A) (hZ : (DiscTuple.addUnit A s).obj Y = Z)
      (Z' : Fin (s + 1) → B)
      (hZ' : (DiscTuple.addUnit B s).obj ((DiscSystem.piMap F s).obj Y) = Z')
      (u : Z' ⟶ (DiscSystem.piMap F (s + 1)).obj Z),
      (∀ a, eqToHom (congrFun hZ' a) ≫ u a =
        (addUnitImages Y).hom a ≫ eqToHom (congrArg F.obj (congrFun hZ a))) →
      (((wholeCocone σ).value.postcomp G).cast (e := c) rfl hZ').hom ≫
          ((((wholeCocone σ).value.postcomp G) (s + 1)).obj ⟨c⟩).map u ≫ (lam.isoAt c Z).inv =
        ((((wholeCocone σ).value.postcomp G) (s + 1)).obj ⟨c⟩).map (addUnitImages Y).hom ≫
          (lam.isoAt c _).inv ≫ Y₁.map (w₁.cast (e := c) rfl hZ).hom := by
    rintro Z rfl Z' rfl u hu
    obtain rfl : u = (addUnitImages Y).hom :=
      funext fun a => (Category.id_comp _).symm.trans ((hu a).trans (Category.comp_id _))
    simp [DiscSystem.Value.cast]
    exact whisker_eq _ (Category.comp_id _).symm
  refine read_square (map_comp_square G (coordTo_unit κ d h ν FX hX')
    (coordTo_natural κ d ν₁ (addUnitImages X).hom)) ?_
  simp only [Category.assoc]
  refine (whisker_eq _ (Category.assoc _ _ _)).trans ?_
  refine (whisker_eq _ (whisker_eq _ (tail _ hX _ hX' _ (Fin.cases ?_ fun a => ?_)))).trans ?_
  rotate_left
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  rw [Functor.map_comp]
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (Y₁.map_comp _ _).symm))
  refine (whisker_eq _ (((reassoc_of% (unitAt_isoAt lam c Y)) _))).trans ?_
  refine (whisker_eq _ (Category.assoc _ _ _)).trans ?_
  exact (reassoc_of% (cast_isoAt_map lam (subConfig_drop d h ν) rfl rfl)) _

/-- Away from the disc of the forgotten disc, forgetting is read as a cast. -/
theorem readAt_unit_of_ne (d : DiscConfiguration (r + 1) n) {i : Fin n}
    (h : ¬(Mor.ofConfig d).index 0 = some i)
    (μ : Fin m ≃ Fibre (Mor.ofConfig (compConfig (DiscConfiguration.drop r) d)).index i)
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (hμ : ∀ a, (μ a).1.succ = (ν a).1)
    (X : Fin r → A)
    (hX : (fun a => X (μ a).1) = fun a => (DiscTuple.addUnit A r).obj X (ν a).1) :
    G.map (((coordOps σ n).unitAt d ((DiscSystem.piMap F _).obj X)).hom i ≫
        ((coordValue σ n (r + 1)).obj ⟨d⟩).map (addUnitImages X).hom i) ≫
        (readAt lam d ν ((DiscTuple.addUnit A r).obj X)).hom =
      (readAt lam (compConfig (DiscConfiguration.drop r) d) μ X).hom ≫
        Y₁.map (w₁.cast (subConfig_drop_of_ne d μ ν hμ) hX).hom := by
  let κ := (wholeCocone σ).ops.postcompComparison G
  let FX := (DiscSystem.piMap F r).obj X
  have hX' : (fun a => FX (μ a).1) = fun a => (DiscTuple.addUnit B r).obj FX (ν a).1 :=
    funext fun a => by
      rw [← hμ a]
      rfl
  have tail : ∀ (c c' : DiscConfiguration m 1) (hc : c = c') (Z Z' : Fin m → A) (hZ : Z = Z')
      (W : Fin m → B) (hW : (DiscSystem.piMap F m).obj Z = W)
      (u : W ⟶ (DiscSystem.piMap F m).obj Z'),
      (∀ a, eqToHom (congrFun hW a) ≫ u a = eqToHom (congrArg F.obj (congrFun hZ a))) →
      (((wholeCocone σ).value.postcomp G).cast hc hW).hom ≫
          ((((wholeCocone σ).value.postcomp G) m).obj ⟨c'⟩).map u ≫ (lam.isoAt c' Z').inv =
        (lam.isoAt c Z).inv ≫ Y₁.map (w₁.cast hc hZ).hom := by
    rintro c _ rfl Z _ rfl _ rfl u hu
    obtain rfl : u = 𝟙 _ := funext fun a => (Category.id_comp _).symm.trans (hu a)
    simp [DiscSystem.Value.cast]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  refine read_square (map_comp_square G (coordTo_unit_of_ne κ d h μ ν hμ FX hX')
    (coordTo_natural κ d ν (addUnitImages X).hom)) ((Category.assoc _ _ _).trans ?_)
  refine tail _ _ _ _ _ hX _ hX' _ fun a => ?_
  have key : ∀ (p : Fin (r + 1)) (j : Fin r), p = j.succ → ∀ {b : B}
      (e : b = (DiscTuple.addUnit B r).obj FX p)
      (e' : b = F.obj ((DiscTuple.addUnit A r).obj X p)),
      eqToHom e ≫ (addUnitImages X).hom p = eqToHom e' := by
    rintro p j rfl b rfl e'
    simp [addUnitImages]
    rfl
  exact key _ _ (hμ a).symm _ _

end HalfPlane

end FactorizationHomology.Bridge

end
