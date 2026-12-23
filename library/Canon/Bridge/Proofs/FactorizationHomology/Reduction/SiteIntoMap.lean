/-
The half of a map of pairs at a site modelled by a right action.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SiteUnit

/-!
# The comparison of attaching at a modelled site

At a site modelled by a right action, with products of discs read back through an identification of
discs with labels, acting is attaching, compatibly with the associator, the unit and a loop.

* `DiskFunctor.AttachSite.Model.exists_intoIso`: the comparison with its five equations.
-/

open CategoryTheory Limits MonoidalCategory MonoidalRightAction

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.AttachSite.Model

universe v u vC uC

open Elements

/-- A comparison solved for the inverse comparisons. -/
theorem comp_inv_eq_of_comp_eq {Q : Type*} [Category Q] {x y z u v t w : Q} {s : x ⟶ u} {q : u ⟶ v}
    {r : t ≅ v} {i : t ≅ w} {p : x ≅ y} {p' : y ≅ z} {c : z ⟶ w}
    (h : s ≫ q ≫ r.inv ≫ i.hom = p.hom ≫ p'.hom ≫ c) :
    c ≫ i.inv ≫ r.hom = p'.inv ≫ p.inv ≫ s ≫ q := by
  rw [← cancel_epi p'.hom, ← cancel_epi p.hom, ← reassoc_of% h]
  simp

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {D : F.DiscOperations}
  {A : Type*} [Category A] [MonoidalCategory A] {M : Type*} [Category M] [MonoidalRightAction A M]
  [HasZeroMorphisms A] [HasZeroMorphisms M]
  {N : AttachSite D} {eA : A ⥤ F.obj D.disc} {eM : M ⥤ F.obj N.base}
  (W : N.Model eA eM) {J : F.obj D.disc ⥤ A} (e : J ⋙ eA ≅ 𝟭 (F.obj D.disc))
  (μ : ∀ a b : A, a ⊗ b ≅ J.obj ((D.mul.obj (eA.obj a)).obj (eA.obj b)))
  (ι : 𝟙_ A ≅ J.obj D.one)
  (hμ : ∀ a b : A, (W.mulIso a b).hom = e.inv.app _ ≫ eA.map (μ a b).inv)
  (hlast : ∀ (m : M) (a : A),
    (N.assoc (eM.obj m) (eA.obj a) D.one).hom ≫
        (N.act.map ((D.mul.obj (eA.obj a)).map (e.inv.app D.one ≫ eA.map ι.inv) ≫
          (W.mulIso a (𝟙_ A)).hom ≫ eA.map (ρ_ a).hom)).app (eM.obj m) =
      (N.unit ((N.act.obj (eA.obj a)).obj (eM.obj m))).hom)
  (hfirst : ∀ (m : M) (b : A),
    (N.assoc (eM.obj m) D.one (eA.obj b)).hom ≫
        (N.act.map ((D.mul.map (e.inv.app D.one ≫ eA.map ι.inv)).app (eA.obj b) ≫
          (W.mulIso (𝟙_ A) b).hom ≫ eA.map (λ_ b).hom)).app (eM.obj m) =
      (N.act.obj (eA.obj b)).map (N.unit (eM.obj m)).hom)
  {l : ∀ (m : M) (a : A), m ⊙ᵣ a ⟶ m ⊙ᵣ a}
  (hloop : ∀ (m : M) (a : A),
    move (W.attachF m a) N.loopPath ≫ lift (eM.map (l m a)) = W.attachF m a)

include W hμ hlast hfirst hloop

/-- **Acting is attaching**: the comparison and its equations. -/
theorem exists_intoIso :
    ∃ f : ∀ (m : M) (a : A), eM.obj (m ⊙ᵣ a) ≅ (N.act.obj (eA.obj a)).obj (eM.obj m),
      (∀ {m m' : M} (g : m ⟶ m') (a : A), eM.map (g ⊵ᵣ a) ≫ (f m' a).hom =
        (f m a).hom ≫ (N.act.obj (eA.obj a)).map (eM.map g)) ∧
      (∀ (m : M) {a a' : A} (g : a ⟶ a'), eM.map (m ⊴ᵣ g) ≫ (f m a').hom =
        (f m a).hom ≫ (N.act.map (eA.map g)).app (eM.obj m)) ∧
      (∀ (m : M) (a b : A), eM.map (αᵣ m a b).inv ≫ (f m (a ⊗ b)).hom ≫
          (N.act.map (eA.map (μ a b).hom)).app (eM.obj m) =
        (f (m ⊙ᵣ a) b).hom ≫ (N.act.obj (eA.obj b)).map (f m a).hom ≫
          (N.assoc (eM.obj m) (eA.obj a) (eA.obj b)).hom ≫
            (N.act.map (e.inv.app _)).app (eM.obj m)) ∧
      (∀ m : M, eM.map (ρᵣ[A] m).hom = (f m (𝟙_ A)).hom ≫
        (N.act.map (eA.map ι.hom)).app (eM.obj m) ≫ (N.act.map (e.hom.app D.one)).app (eM.obj m) ≫
          (N.unit (eM.obj m)).hom) ∧
      ∀ (m : M) (a : A), eM.map (l m a) ≫ (f m a).hom =
        (f m a).hom ≫ (N.loop (eM.obj m) (eA.obj a)).hom := by
  let one : D.one ≅ eA.obj (𝟙_ A) := (e.app D.one).symm ≪≫ eA.mapIso ι.symm
  obtain ⟨φ, hU⟩ := W.exists_isUnital one
  let V := W.shiftCoord φ
  have hV : V.IsUnital one := hU
  refine ⟨fun m a => (V.intoIso m a).symm, fun g a => ?_, fun m {_ _} g => ?_, fun m a b => ?_,
    fun m => ?_, fun m a => ?_⟩
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, V.intoIso_natural,
      Iso.inv_hom_id_assoc]
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, V.intoIso_natural_disc,
      Iso.inv_hom_id_assoc]
  · have h := hV.assoc_intoIso (by intro m a; simpa [one, V, shiftCoord_mulIso] using hlast m a)
      (by intro m b; simpa [one, V, shiftCoord_mulIso] using hfirst m b) m a b
    rw [shiftCoord_mulIso, hμ] at h
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc] at h
    exact comp_inv_eq_of_comp_eq (i := V.intoIso m (a ⊗ b))
      (r := (N.act.mapIso (eA.mapIso (μ a b))).app (eM.obj m))
      (p := (N.act.obj (eA.obj b)).mapIso (V.intoIso m a)) (p' := V.intoIso (m ⊙ᵣ a) b) h
  · have h := hV m
    simp only [one, unitComposite, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom,
      Functor.map_comp, NatTrans.comp_app, Category.assoc] at h
    simp only [Iso.symm_hom]
    rw [← h]
    simp only [← NatTrans.comp_app_assoc, ← Functor.map_comp_assoc]
    simp
    rw [← NatTrans.comp_app_assoc, ← N.act.map_comp, ← eA.map_comp, Iso.hom_inv_id]
    simp
  · have h := V.loop_intoIso (m := m) (a := a) (e := l m a) (hloop m a)
    simp only [Iso.symm_hom]
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end FactorizationHomology.Bridge.DiskFunctor.AttachSite.Model

end
