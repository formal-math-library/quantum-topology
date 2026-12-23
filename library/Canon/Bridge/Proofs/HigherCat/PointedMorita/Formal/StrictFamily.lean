import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.WeakCalculus

/-!
# Families of restrictions

A family on a chain length gives a chain for every operator into it, with coherent paths from the
restriction of one to the other.  Families restrict strictly and have the strict pointwise tensor
product; their arrows are the natural families of arrows, each determined by its component at the
identity operator.

## Main definitions

* `HigherCat.PointedMorita.WeakCalculus.Family`, `HigherCat.PointedMorita.WeakCalculus.FamilyHom`
* `HigherCat.PointedMorita.WeakCalculus.Family.ofPaths`: the family of a chain and paths out of
  its restrictions.
* `HigherCat.PointedMorita.WeakCalculus.Family.of`: the family of the restrictions of a chain.
* `HigherCat.PointedMorita.WeakCalculus.families`: the data of the families.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita.WeakCalculus

/-- Chains for all operators into a length, with coherent paths from their restrictions. -/
@[ext]
structure Family (E : WeakCalculus.{u}) (n : ℕ) : Type u where
  /-- The chain at an operator. -/
  pt {m : ℕ} : (⦋m⦌ ⟶ ⦋n⦌) → E.Ob m
  /-- The path from a restriction. -/
  cmp {l m : ℕ} : (⦋l⦌ ⟶ ⦋m⦌) → (⦋m⦌ ⟶ ⦋n⦌) → E.Mor l
  isPath_cmp {l m : ℕ} (ψ : ⦋l⦌ ⟶ ⦋m⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) : E.IsPath (cmp ψ θ)
  src_cmp {l m : ℕ} (ψ : ⦋l⦌ ⟶ ⦋m⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) : E.src (cmp ψ θ) = E.res ψ (pt θ)
  tgt_cmp {l m : ℕ} (ψ : ⦋l⦌ ⟶ ⦋m⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) : E.tgt (cmp ψ θ) = pt (ψ ≫ θ)
  cmp_comp {k l m : ℕ} (χ : ⦋k⦌ ⟶ ⦋l⦌) (ψ : ⦋l⦌ ⟶ ⦋m⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    E.comp (E.resM χ (cmp ψ θ)) (cmp χ (ψ ≫ θ))
      ((E.tgt_resM χ _).trans ((congrArg (E.res χ) (tgt_cmp ψ θ)).trans (src_cmp χ _).symm)) =
        cmp (χ ≫ ψ) θ

/-- A natural family of arrows between two families. -/
@[ext]
structure FamilyHom (E : WeakCalculus.{u}) (n : ℕ) : Type u where
  /-- The source family. -/
  dom : Family E n
  /-- The target family. -/
  cod : Family E n
  /-- The arrow at an operator. -/
  app {m : ℕ} : (⦋m⦌ ⟶ ⦋n⦌) → E.Mor m
  src_app {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) : E.src (app θ) = dom.pt θ
  tgt_app {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) : E.tgt (app θ) = cod.pt θ
  natural {l m : ℕ} (ψ : ⦋l⦌ ⟶ ⦋m⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    E.Commutes (dom.cmp ψ θ) (app (ψ ≫ θ)) (E.resM ψ (app θ)) (cod.cmp ψ θ)

variable {E : WeakCalculus.{u}} {l m n : ℕ}

namespace Family

/-- The path from the restriction along an identity is the identity. -/
theorem cmp_id (x : Family E n) (θ : ⦋m⦌ ⟶ ⦋n⦌) : x.cmp (𝟙 _) θ = E.one (x.pt θ) := by
  have e := x.cmp_comp (𝟙 _) (𝟙 _) θ
  simp only [E.resM_id, Category.id_comp] at e
  have hs : E.src (x.cmp (𝟙 _) θ) = x.pt θ := (x.src_cmp _ _).trans (E.res_id _)
  have ht : E.tgt (x.cmp (𝟙 _) θ) = x.pt θ :=
    (x.tgt_cmp _ _).trans (congrArg x.pt (Category.id_comp θ))
  refine cancel_left (x.isPath_cmp _ _) (h := ht.trans hs.symm)
    (h' := ht.trans (E.src_one _).symm) ?_
  exact e.trans (E.comp_one' _).symm

/-- The family of a chain and paths out of its restrictions. -/
noncomputable def ofPaths (z : E.Ob n) (u : ∀ {m : ℕ}, (⦋m⦌ ⟶ ⦋n⦌) → E.Mor m)
    (hu : ∀ {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌), E.IsPath (u θ))
    (hz : ∀ {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌), E.src (u θ) = E.res θ z) : Family E n where
  pt θ := E.tgt (u θ)
  cmp ψ θ := E.comp (E.symmPath (E.isPath_resM ψ (hu θ))) (u (ψ ≫ θ))
    (by rw [tgt_symmPath, E.src_resM, hz, hz, E.res_res])
  isPath_cmp ψ θ := E.isPath_comp _ (isPath_symmPath _) (hu _)
  src_cmp ψ θ := by rw [E.src_comp, src_symmPath, E.tgt_resM]
  tgt_cmp ψ θ := E.tgt_comp _ _ _
  cmp_comp χ ψ θ := by
    have key : ∀ {a b : ℕ} (ρ : ⦋a⦌ ⟶ ⦋b⦌) (σ : ⦋b⦌ ⟶ ⦋n⦌) (h₁) (h₂),
        E.comp (E.resM ρ (u σ)) (E.comp (E.symmPath (E.isPath_resM ρ (hu σ))) (u (ρ ≫ σ)) h₁) h₂ =
          u (ρ ≫ σ) := fun ρ σ h₁ h₂ => by
      rw [← E.assoc _ _ _ (src_symmPath _).symm h₁, E.comp_congr (comp_symmPath _ _) rfl,
        E.one_comp']
    refine cancel_left (E.isPath_resM (χ ≫ ψ) (hu θ))
      (h := by simp only [E.src_comp, E.src_resM, src_symmPath, E.tgt_resM, E.res_res])
      (h' := by rw [E.src_comp, src_symmPath]) ?_
    rw [key, ← E.assoc]
    · refine (E.comp_congr ?_ rfl _).trans ((key χ (ψ ≫ θ) ?_ ?_).trans
        (congrArg u (Category.assoc χ ψ θ).symm))
      · rw [E.comp_congr (E.resM_resM χ ψ _).symm rfl, ← E.resM_comp, key]
        rw [E.src_comp, src_symmPath]
      · rw [tgt_symmPath, E.src_resM, hz, hz, E.res_res]
      · rw [E.src_comp, src_symmPath]
    · rw [E.tgt_resM, E.src_resM, E.src_comp, src_symmPath, E.tgt_resM, E.res_res]

/-- The defining property of the paths of `ofPaths`. -/
theorem eq_ofPaths_cmp (z : E.Ob n) (u : ∀ {m : ℕ}, (⦋m⦌ ⟶ ⦋n⦌) → E.Mor m)
    (hu : ∀ {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌), E.IsPath (u θ))
    (hz : ∀ {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌), E.src (u θ) = E.res θ z) (ψ : ⦋l⦌ ⟶ ⦋m⦌)
    (θ : ⦋m⦌ ⟶ ⦋n⦌) {c : E.Mor l} (h : E.tgt (E.resM ψ (u θ)) = E.src c)
    (e : E.comp (E.resM ψ (u θ)) c h = u (ψ ≫ θ)) : (ofPaths z u hu hz).cmp ψ θ = c := by
  change E.comp (E.symmPath _) (u (ψ ≫ θ)) _ = c
  rw [E.comp_congr rfl e.symm, ← E.assoc _ _ _ (tgt_symmPath _) h,
    E.comp_congr (symmPath_comp _ _) rfl, E.one_comp']

/-- The family of the restrictions of a chain. -/
def of (x : E.Ob n) : Family E n where
  pt θ := E.res θ x
  cmp ψ θ := E.one (E.res (ψ ≫ θ) x)
  isPath_cmp _ _ := E.isPath_one _
  src_cmp ψ θ := by rw [E.src_one, E.res_res]
  tgt_cmp ψ θ := E.tgt_one _
  cmp_comp χ ψ θ := by
    rw [E.comp_one', E.resM_one, E.res_res, Category.assoc]

/-- The restriction of a family. -/
def restrict (ρ : ⦋m⦌ ⟶ ⦋n⦌) (x : Family E n) : Family E m where
  pt θ := x.pt (θ ≫ ρ)
  cmp ψ θ := x.cmp ψ (θ ≫ ρ)
  isPath_cmp ψ θ := x.isPath_cmp ψ _
  src_cmp ψ θ := x.src_cmp ψ _
  tgt_cmp ψ θ := (x.tgt_cmp ψ _).trans (congrArg x.pt (Category.assoc _ _ _).symm)
  cmp_comp χ ψ θ := by
    simp only [Category.assoc]
    exact x.cmp_comp χ ψ _

/-- The tensor product of two families. -/
def tensor (x y : Family E n) : Family E n where
  pt θ := E.ten (x.pt θ) (y.pt θ)
  cmp ψ θ := E.tenM (x.cmp ψ θ) (y.cmp ψ θ)
  isPath_cmp ψ θ := E.isPath_tenM (x.isPath_cmp ψ θ) (y.isPath_cmp ψ θ)
  src_cmp ψ θ := by rw [E.src_tenM, x.src_cmp, y.src_cmp, E.res_ten]
  tgt_cmp ψ θ := by rw [E.tgt_tenM, x.tgt_cmp, y.tgt_cmp]
  cmp_comp χ ψ θ := by
    rw [E.comp_congr (E.resM_tenM χ _ _) rfl]
    exact (E.tenM_comp _ _ _ _ _ _).symm.trans
      (congrArg₂ E.tenM (x.cmp_comp χ ψ θ) (y.cmp_comp χ ψ θ))

end Family

namespace FamilyHom

/-- The identity of a family. -/
def id (x : Family E n) : FamilyHom E n where
  dom := x
  cod := x
  app θ := E.one (x.pt θ)
  src_app _ := E.src_one _
  tgt_app _ := E.tgt_one _
  natural ψ θ := (E.resM_one ψ (x.pt θ)).symm ▸
    SquareData.commutes_one_self (x.src_cmp ψ θ) (x.tgt_cmp ψ θ)

/-- The composite of two natural families. -/
def comp (f g : FamilyHom E n) (h : f.cod = g.dom) : FamilyHom E n where
  dom := f.dom
  cod := g.cod
  app θ := E.comp (f.app θ) (g.app θ) (by rw [f.tgt_app, g.src_app, h])
  src_app θ := (E.src_comp _ _ _).trans (f.src_app θ)
  tgt_app θ := (E.tgt_comp _ _ _).trans (g.tgt_app θ)
  natural ψ θ := by
    rw [E.resM_comp]
    exact (f.natural ψ θ).comp (h ▸ g.natural ψ θ) _ _

/-- The restriction of a natural family. -/
def restrict (ρ : ⦋m⦌ ⟶ ⦋n⦌) (f : FamilyHom E n) : FamilyHom E m where
  dom := f.dom.restrict ρ
  cod := f.cod.restrict ρ
  app θ := f.app (θ ≫ ρ)
  src_app θ := f.src_app _
  tgt_app θ := f.tgt_app _
  natural ψ θ := by
    rw [Category.assoc]
    exact f.natural ψ _

/-- The tensor product of two natural families. -/
def tensor (f g : FamilyHom E n) : FamilyHom E n where
  dom := f.dom.tensor g.dom
  cod := f.cod.tensor g.cod
  app θ := E.tenM (f.app θ) (g.app θ)
  src_app θ := by rw [E.src_tenM, f.src_app, g.src_app]; rfl
  tgt_app θ := by rw [E.tgt_tenM, f.tgt_app, g.tgt_app]; rfl
  natural ψ θ := (E.resM_tenM ψ (f.app θ) (g.app θ)).symm ▸
    (f.natural ψ θ).tenM (g.natural ψ θ)

/-- The natural family of the restrictions of an arrow. -/
def of (f : E.Mor n) : FamilyHom E n where
  dom := Family.of (E.src f)
  cod := Family.of (E.tgt f)
  app θ := E.resM θ f
  src_app θ := E.src_resM θ f
  tgt_app θ := E.tgt_resM θ f
  natural ψ θ := (E.resM_resM ψ θ f).symm ▸
    SquareData.commutes_one (E.src_resM _ f) (E.tgt_resM _ f)

/-- The component at an operator is the conjugate of the restricted component at the identity. -/
theorem commutes_app (f : FamilyHom E n) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    E.Commutes (f.dom.cmp θ (𝟙 _)) (f.app θ) (E.resM θ (f.app (𝟙 _))) (f.cod.cmp θ (𝟙 _)) := by
  simpa only [Category.comp_id] using f.natural θ (𝟙 _)

/-- Natural families are equal when their ends and their components at the identity are. -/
theorem ext_id {f g : FamilyHom E n} (hd : f.dom = g.dom) (hc : f.cod = g.cod)
    (h : f.app (𝟙 _) = g.app (𝟙 _)) : f = g := by
  refine FamilyHom.ext hd hc ?_
  funext m θ
  refine commutes_unique_right (f.dom.isPath_cmp θ (𝟙 _)) (f.commutes_app θ) ?_
  rw [hd, hc, h]
  exact g.commutes_app θ

/-- An arrow between the chains of two families at the identity extends to a natural family. -/
theorem exists_of_app_id (x y : Family E n) (a : E.Mor n) (hs : E.src a = x.pt (𝟙 _))
    (ht : E.tgt a = y.pt (𝟙 _)) :
    ∃ f : FamilyHom E n, f.dom = x ∧ f.cod = y ∧ f.app (𝟙 _) = a := by
  have hex : ∀ {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌),
      ∃! c, E.Commutes (x.cmp θ (𝟙 _)) c (E.resM θ a) (y.cmp θ (𝟙 _)) := fun θ =>
    existsUnique_commutes (x.isPath_cmp θ _) (by rw [x.src_cmp, E.src_resM, hs])
      (by rw [E.tgt_resM, ht, y.src_cmp])
  let c {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) : E.Mor m := (hex θ).choose
  have hc : ∀ {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌),
      E.Commutes (x.cmp θ (𝟙 _)) (c θ) (E.resM θ a) (y.cmp θ (𝟙 _)) := fun θ =>
    (hex θ).choose_spec.1
  refine ⟨⟨x, y, c, fun θ => ?_, fun θ => ?_, fun {l m} ψ θ => ?_⟩, rfl, rfl, ?_⟩
  · obtain ⟨h, _, _⟩ := hc θ
    rw [← h, x.tgt_cmp, Category.comp_id]
  · obtain ⟨_, _, e⟩ := hc θ
    have e' := congrArg E.tgt e
    rw [E.tgt_comp, E.tgt_comp, y.tgt_cmp, Category.comp_id] at e'
    exact e'
  · obtain ⟨b, hb, -⟩ := existsUnique_commutes (b := E.resM ψ (c θ)) (q := y.cmp ψ θ)
      (x.isPath_cmp ψ θ)
      (by rw [x.src_cmp, E.src_resM]; obtain ⟨h, _, _⟩ := hc θ
          rw [← h, x.tgt_cmp, Category.comp_id])
      (by rw [E.tgt_resM, y.src_cmp]; obtain ⟨_, _, e⟩ := hc θ
          have e' := congrArg E.tgt e
          rw [E.tgt_comp, E.tgt_comp, y.tgt_cmp, Category.comp_id] at e'
          rw [e'])
    have hx := x.cmp_comp ψ θ (𝟙 _)
    have hy := y.cmp_comp ψ θ (𝟙 _)
    simp only [Category.comp_id] at hx hy
    have hp := ((hc θ).resM ψ).paste hb
      (by rw [E.tgt_resM, x.tgt_cmp, Category.comp_id, x.src_cmp])
      (by rw [E.tgt_resM, y.tgt_cmp, Category.comp_id, y.src_cmp])
    rw [E.resM_resM, hx, hy] at hp
    rwa [← commutes_unique_right (x.isPath_cmp _ _) hp (hc (ψ ≫ θ))]
  · obtain ⟨h, k, e⟩ := hc (𝟙 _)
    rw [E.comp_congr (x.cmp_id _) rfl, E.comp_congr (E.resM_id a) (y.cmp_id _), E.one_comp',
      E.comp_one'] at e
    exact e

end FamilyHom

variable (E)

/-- The data of the families, with strict restrictions and tensor product. -/
def families : SquareData.{u} where
  Ob := Family E
  Mor := FamilyHom E
  src f := f.dom
  tgt f := f.cod
  one x := FamilyHom.id x
  comp f g h := f.comp g h
  src_one _ := rfl
  tgt_one _ := rfl
  src_comp _ _ _ := rfl
  tgt_comp _ _ _ := rfl
  one_comp f := FamilyHom.ext_id rfl rfl (E.one_comp' _)
  comp_one f := FamilyHom.ext_id rfl rfl (E.comp_one' _)
  assoc f g k h h' := FamilyHom.ext_id rfl rfl (E.assoc _ _ _ _ _)
  res ρ x := x.restrict ρ
  resM ρ f := f.restrict ρ
  res_id x := by ext <;> simp [Family.restrict]
  res_res ψ θ x := by ext <;> simp [Family.restrict]
  resM_id f := FamilyHom.ext_id (by ext <;> simp [FamilyHom.restrict, Family.restrict])
    (by ext <;> simp [FamilyHom.restrict, Family.restrict]) (by simp [FamilyHom.restrict])
  resM_resM ψ θ f := FamilyHom.ext_id (by ext <;> simp [FamilyHom.restrict, Family.restrict])
    (by ext <;> simp [FamilyHom.restrict, Family.restrict]) (by simp [FamilyHom.restrict])
  src_resM _ _ := rfl
  tgt_resM _ _ := rfl
  resM_one _ _ := rfl
  resM_comp _ _ _ _ := rfl
  unit n := Family.of (E.unit n)
  ten x y := x.tensor y
  tenM f g := f.tensor g
  ten_assoc x y z := by ext <;> simp [Family.tensor, E.ten_assoc, E.tenM_assoc]
  unit_ten x := by
    ext <;> simp [Family.tensor, Family.of, E.res_unit, E.unit_ten, E.unit_tenM]
  ten_unit x := by
    ext <;> simp [Family.tensor, Family.of, E.res_unit, E.ten_unit, E.tenM_unit]
  tenM_assoc f g k := FamilyHom.ext_id
    (by ext <;> simp [FamilyHom.tensor, Family.tensor, E.ten_assoc, E.tenM_assoc])
    (by ext <;> simp [FamilyHom.tensor, Family.tensor, E.ten_assoc, E.tenM_assoc])
    (E.tenM_assoc _ _ _)
  unit_tenM f := FamilyHom.ext_id
    (by ext <;> simp [FamilyHom.tensor, FamilyHom.id, Family.tensor, Family.of, E.res_unit,
      E.unit_ten, E.unit_tenM])
    (by ext <;> simp [FamilyHom.tensor, FamilyHom.id, Family.tensor, Family.of, E.res_unit,
      E.unit_ten, E.unit_tenM])
    (by simp [FamilyHom.tensor, FamilyHom.id, Family.of, E.res_unit, E.unit_tenM])
  tenM_unit f := FamilyHom.ext_id
    (by ext <;> simp [FamilyHom.tensor, FamilyHom.id, Family.tensor, Family.of, E.res_unit,
      E.ten_unit, E.tenM_unit])
    (by ext <;> simp [FamilyHom.tensor, FamilyHom.id, Family.tensor, Family.of, E.res_unit,
      E.ten_unit, E.tenM_unit])
    (by simp [FamilyHom.tensor, FamilyHom.id, Family.of, E.res_unit, E.tenM_unit])
  src_tenM _ _ := rfl
  tgt_tenM _ _ := rfl
  tenM_one x y := FamilyHom.ext_id rfl rfl (E.tenM_one _ _)
  tenM_comp f g f' g' h h' := FamilyHom.ext_id rfl rfl (E.tenM_comp _ _ _ _ _ _)
  res_ten _ _ _ := rfl
  res_unit ρ := by ext <;> simp [Family.restrict, Family.of, E.res_unit]
  resM_tenM _ _ _ := rfl

/-- A natural family is invertible exactly when its component at the identity is. -/
theorem families_isIso_iff (f : FamilyHom E n) :
    E.families.IsIso f ↔ E.IsIso (f.app (𝟙 _)) := by
  constructor
  · rintro ⟨g, h, h', e, e'⟩
    have e₀ := congrArg (fun k : FamilyHom E n => k.app (𝟙 ⦋n⦌)) e
    have e₁ := congrArg (fun k : FamilyHom E n => k.app (𝟙 ⦋n⦌)) e'
    refine ⟨g.app (𝟙 _), ?_, ?_, ?_, ?_⟩
    · rw [f.tgt_app, g.src_app]; exact congrArg (fun x : Family E n => x.pt (𝟙 ⦋n⦌)) h
    · rw [g.tgt_app, f.src_app]; exact congrArg (fun x : Family E n => x.pt (𝟙 ⦋n⦌)) h'
    · exact e₀.trans (congrArg E.one (f.src_app _).symm)
    · exact e₁.trans (congrArg E.one (f.tgt_app _).symm)
  · rintro ⟨b, h, h', e, e'⟩
    obtain ⟨g, hd, hc, hb⟩ := FamilyHom.exists_of_app_id f.cod f.dom b
      (h.symm.trans (f.tgt_app _)) (h'.trans (f.src_app _))
    refine ⟨g, hd.symm, hc, FamilyHom.ext_id rfl hc ?_, FamilyHom.ext_id hd rfl ?_⟩
    · exact (E.comp_congr rfl hb _).trans (e.trans (congrArg E.one (f.src_app _)))
    · exact (E.comp_congr hb rfl _).trans (e'.trans (congrArg E.one (f.tgt_app _)))

end HigherCat.PointedMorita.WeakCalculus
