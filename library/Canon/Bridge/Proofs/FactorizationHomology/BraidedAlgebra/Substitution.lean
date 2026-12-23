/-
Comparisons after a morphism which are fixed by the identity and by the generators before it.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.ValComparison
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.AtomValue

/-!
# Substitution of values

The comparisons of the values after a morphism with a functor which at the identity are a given
one and commute with the generators before are unique.  They compose and follow paths.

## Main definitions

* `FactorizationHomology.Bridge.HalfPlane.Commutes`: a comparison after a morphism commutes with
  one before.
* `HalfPlane.IsSubstitution`: fixed at the identity and commuting with the three generators.
* `HalfPlane.PostIso.convert`, `PostIso.trans`, `PostIso.move`: change of functor, composition,
  transport along a path.

## Main results

* `HalfPlane.IsSubstitution.unique`: there is at most one.
* `HalfPlane.IsSubstitution.trans`, `IsSubstitution.move`: they compose and follow paths.
* `HalfPlane.Mor.map_interchange`: paths of both factors of a composite may be run in either
  order.
-/

open CategoryTheory MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u

variable {j l l' m n : ℕ}

namespace Mor

/-- A path of first factors gives one of composites. -/
abbrev pathPost {f f' : Mor l m} (δ : Path f f') (g : Mor m n) : Path (f.comp g) (f'.comp g) :=
  δ.map (postMap g).continuous

/-- A path of second factors gives one of composites. -/
abbrev pathPre (f : Mor l m) {g g' : Mor m n} (γ : Path g g') : Path (f.comp g) (f.comp g') :=
  γ.map (preMap f).continuous

/-- Composition of morphisms of given indices, in both variables. -/
def compBoth (p : Fin l → Option (Fin m)) (q : Fin m → Option (Fin n)) :
    C((∀ i, Emb (Fibre p i)) × (∀ x, Emb (Fibre q x)), Mor l n) where
  toFun F := Mor.comp ⟨p, F.1⟩ ⟨q, F.2⟩
  continuous_toFun := by
    show Continuous fun F : (∀ i, Emb (Fibre p i)) × (∀ x, Emb (Fibre q x)) =>
      (⟨fun i => (p i).bind q, fun x => Emb.select (mid p q x) (injective_mid _ _ x)
        (Emb.substitute (F.2 x, fun i => F.1 i.1))⟩ : Mor l n)
    exact continuous_sigmaMk.comp (continuous_pi fun x =>
      (Emb.select (mid p q x) (injective_mid _ _ x)).continuous.comp
        (Emb.substitute.continuous.comp (((continuous_apply x).comp continuous_snd).prodMk
          (continuous_pi fun i => (continuous_apply i.1).comp continuous_fst))))

/-- Paths of both factors of a composite may be run in either order. -/
theorem map_interchange {f f' : Mor l m} (δ : Path f f') {g g' : Mor m n} (γ : Path g g') :
    Path.Homotopic.Quotient.trans
        (Path.Homotopic.Quotient.mk (pathPost δ g))
        (Path.Homotopic.Quotient.mk (pathPre f' γ)) =
      Path.Homotopic.Quotient.trans
        (Path.Homotopic.Quotient.mk (pathPre f γ))
        (Path.Homotopic.Quotient.mk (pathPost δ g')) := by
  obtain ⟨p, F⟩ := f
  obtain ⟨p', F'⟩ := f'
  obtain ⟨q, G⟩ := g
  obtain ⟨q', G'⟩ := g'
  obtain rfl : p = p' := index_eq_of_joined ⟨δ⟩
  obtain rfl : q = q' := index_eq_of_joined ⟨γ⟩
  obtain ⟨P, rfl⟩ := exists_path δ
  obtain ⟨Q, rfl⟩ := exists_path γ
  have h₁ : Path.Homotopic.Quotient.trans
        (Path.Homotopic.prod (.mk P) (Path.Homotopic.Quotient.mk (Path.refl G)))
        (Path.Homotopic.prod (Path.Homotopic.Quotient.mk (Path.refl F')) (.mk Q)) =
      Path.Homotopic.Quotient.trans
        (Path.Homotopic.prod (Path.Homotopic.Quotient.mk (Path.refl F)) (.mk Q))
        (Path.Homotopic.prod (.mk P) (Path.Homotopic.Quotient.mk (Path.refl G'))) := by
    simp [Path.Homotopic.comp_prod_eq_prod_comp]
  have h₂ : ((P.prod (Path.refl G)).trans ((Path.refl F').prod Q)).Homotopic
      (((Path.refl F).prod Q).trans (P.prod (Path.refl G'))) := Quotient.exact h₁
  have key := h₂.map (compBoth p q)
  rw [Path.map_trans, Path.map_trans] at key
  exact Quotient.sound key

end Mor

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  (σ : DiscCocone k A A orientation)

/-- The value at a morphism. -/
abbrev valAt (f : Mor m n) : (Fin m → A) ⥤ (Fin n → A) :=
  (Val σ m n).obj ⟨f⟩

/-- The values at equal morphisms. -/
def valCast {f f' : Mor m n} (e : f = f') : valAt σ f ⟶ valAt σ f' :=
  eqToHom (congrArg (valAt σ) e)

/-- The values along a path. -/
def valPath {f f' : Mor m n} (γ : Path f f') : valAt σ f ⟶ valAt σ f' :=
  (Val σ m n).map (X := ⟨f⟩) (Y := ⟨f'⟩) (Path.Homotopic.Quotient.mk γ)

instance {f f' : Mor m n} (γ : Path f f') : IsIso (valPath σ γ) :=
  inferInstanceAs (IsIso ((Val σ m n).map (X := ⟨f⟩) (Y := ⟨f'⟩) _))

instance {f f' : Mor m n} (e : f = f') : IsIso (valCast σ e) :=
  inferInstanceAs (IsIso (eqToHom (congrArg (valAt σ) e)))

@[simp]
theorem valCast_refl {f : Mor m n} (e : f = f) : valCast σ e = 𝟙 _ :=
  rfl

/-- Casts compose. -/
@[reassoc (attr := simp)]
theorem valCast_trans {f f' f'' : Mor m n} (e : f = f') (e' : f' = f'') (X : Fin m → A) :
    (valCast σ e).app X ≫ (valCast σ e').app X = (valCast σ (e.trans e')).app X := by
  subst e e'
  simp

/-- Casts compose to any cast between their ends. -/
theorem valCast_comp {f f' f'' : Mor m n} (e : f = f') (e' : f' = f'') (e'' : f = f'')
    (X : Fin m → A) : (valCast σ e).app X ≫ (valCast σ e').app X = (valCast σ e'').app X := by
  subst e e'
  simp

/-- The values along paths equal up to casts. -/
theorem valPath_congr {f f' g g' : Mor m n} (γ : Path f f') (δ : Path g g')
    (h : ∀ t, γ t = δ t) (e : f = g) (e' : g' = f') :
    valPath σ γ = valCast σ e ≫ valPath σ δ ≫ valCast σ e' :=
  map_path_congr (Val σ m n) γ δ h

/-- The values follow paths of both factors in either order. -/
theorem valPath_interchange {f f' : Mor l m} (δ : Path f f') {g g' : Mor m n} (γ : Path g g') :
    valPath σ (Mor.pathPost δ g) ≫ valPath σ (Mor.pathPre f' γ) =
      valPath σ (Mor.pathPre f γ) ≫ valPath σ (Mor.pathPost δ g') :=
  ((Val σ l n).map_comp _ _).symm.trans
    ((congrArg (Val σ l n).map (Mor.map_interchange δ γ)).trans ((Val σ l n).map_comp _ _))

section Keys

/-- The value of a comparison at a generator, from its value at the identity and its square with
the generator, the casts being arbitrary morphisms. -/
theorem atId_gen_key {C D : Type*} [Category C] [Category D] (L : C ⥤ D) {a₀ a₁ a₂ a₃ : C}
    {d₀ d₁ d₂ d₃ d₄ : D} (c : a₀ ⟶ a₁) (p : a₁ ⟶ a₂) (i : a₂ ⟶ a₃) (t : d₀ ⟶ L.obj a₀)
    (t' : d₁ ⟶ L.obj a₁) (cB : d₀ ⟶ d₁) (c₂ : d₂ ⟶ d₁) (p' : d₂ ⟶ d₃) (t₀ : d₃ ⟶ L.obj a₂)
    (cI : d₃ ⟶ d₄) (cP : d₂ ⟶ d₀) [Epi cP] (p₀ : d₀ ⟶ d₄) (e₀ : d₄ ⟶ L.obj a₃)
    (h₁ : cB ≫ t' = t ≫ L.map c) (h₂ : p' ≫ t₀ = c₂ ≫ t' ≫ L.map p)
    (h₃ : t₀ ≫ L.map i = cI ≫ e₀) (h₄ : cP ≫ p₀ = p' ≫ cI) (hc : cP ≫ cB = c₂) :
    t ≫ L.map (c ≫ p ≫ i) = p₀ ≫ e₀ := by
  rw [← cancel_epi cP, reassoc_of% h₄, ← h₃, reassoc_of% h₂, ← hc, L.map_comp, L.map_comp,
    ← reassoc_of% h₁, Category.assoc]

/-- The value of a composed comparison at the identity, the casts being arbitrary morphisms. -/
theorem atId_trans_key {C D : Type*} [Category C] [Category D] (L : C ⥤ D) {a₀ a₁ a₂ : C}
    {d₀ d₁ d₂ d₃ : D} (c₀ : d₀ ⟶ d₁) (t₁ : d₁ ⟶ L.obj a₀) (ta : a₀ ⟶ a₁) (i' : a₁ ⟶ a₂)
    (cA : a₀ ⟶ a₂) (inv₁ : L.obj a₁ ⟶ d₂) (i : d₂ ⟶ d₃) (inv₀ : L.obj a₂ ⟶ d₃)
    (t₀ : d₃ ⟶ L.obj a₂) (cH : d₁ ⟶ d₃) (cT : d₀ ⟶ d₃) (hn : L.map i' ≫ inv₀ = inv₁ ≫ i)
    (ha : ta ≫ i' = cA) (h₃ : cH ≫ t₀ = t₁ ≫ L.map cA) (hi : t₀ ≫ inv₀ = 𝟙 _)
    (hc : c₀ ≫ cH = cT) : (c₀ ≫ t₁ ≫ L.map ta ≫ inv₁) ≫ i = cT := by
  rw [Category.assoc, Category.assoc, Category.assoc, ← hn, ← L.map_comp_assoc, ha,
    ← reassoc_of% h₃, hi, Category.comp_id, hc]

end Keys

/-- Comparisons of the values before a morphism with those preceded by a functor. -/
abbrev PreIso (b : Mor l m) (Lb : (Fin l → A) ⥤ (Fin m → A)) :=
  ∀ n : ℕ, FundamentalGroupoid.map (Mor.preMap (n := n) b) ⋙ Val σ l n ≅
    Val σ m n ⋙ (Functor.whiskeringLeft _ _ _).obj Lb

variable {σ}

section Apps

variable {b : Mor l' l} {Lb : (Fin l' → A) ⥤ (Fin l → A)} {h : Mor m n}
  {L : (Fin m → A) ⥤ (Fin n → A)}

/-- A comparison before a morphism, there. -/
def preApp (γ : PreIso σ b Lb) (g : Mor l n) : valAt σ (b.comp g) ⟶ Lb ⋙ valAt σ g :=
  (γ n).hom.app ⟨g⟩

/-- A comparison after a morphism, there. -/
def postApp (θ : PostIso σ h L) (g : Mor l m) : valAt σ (g.comp h) ⟶ valAt σ g ⋙ L :=
  (θ l).hom.app ⟨g⟩

/-- A comparison after a morphism, there, with its inverse. -/
def postAppIso (θ : PostIso σ h L) (g : Mor l m) : valAt σ (g.comp h) ≅ valAt σ g ⋙ L :=
  (θ l).app ⟨g⟩

instance (γ : PreIso σ b Lb) (g : Mor l n) : IsIso (preApp γ g) :=
  inferInstanceAs (IsIso ((γ n).hom.app ⟨g⟩))

instance (θ : PostIso σ h L) (g : Mor l m) : IsIso (postApp θ g) :=
  inferInstanceAs (IsIso ((θ l).hom.app ⟨g⟩))

/-- Comparisons before a morphism at equal morphisms. -/
theorem preApp_congr (γ : PreIso σ b Lb) {g g' : Mor l n} (e : g = g') (X : Fin l' → A) :
    (valCast σ (congrArg b.comp e)).app X ≫ (preApp γ g').app X =
      (preApp γ g).app X ≫ (valCast σ e).app (Lb.obj X) := by
  subst e
  simp

/-- Comparisons after a morphism at equal morphisms. -/
theorem postApp_congr (θ : PostIso σ h L) {g g' : Mor l m} (e : g = g') (X : Fin l → A) :
    (valCast σ (congrArg (Mor.comp · h) e)).app X ≫ (postApp θ g').app X =
      (postApp θ g).app X ≫ L.map ((valCast σ e).app X) := by
  subst e
  simp

/-- Comparisons before a morphism follow paths. -/
theorem preApp_path (γ : PreIso σ b Lb) {g g' : Mor l n} (δ : Path g g') (X : Fin l' → A) :
    (valPath σ (Mor.pathPre b δ)).app X ≫ (preApp γ g').app X =
      (preApp γ g).app X ≫ (valPath σ δ).app (Lb.obj X) :=
  congr_app ((γ n).hom.naturality (X := ⟨g⟩) (Y := ⟨g'⟩) (Path.Homotopic.Quotient.mk δ)) X

/-- Comparisons after a morphism follow paths. -/
theorem postApp_path (θ : PostIso σ h L) {g g' : Mor l m} (δ : Path g g') (X : Fin l → A) :
    (valPath σ (Mor.pathPost δ h)).app X ≫ (postApp θ g').app X =
      (postApp θ g).app X ≫ L.map ((valPath σ δ).app X) :=
  congr_app ((θ l).hom.naturality (X := ⟨g⟩) (Y := ⟨g'⟩) (Path.Homotopic.Quotient.mk δ)) X

variable (θ : PostIso σ h L) (γ : PreIso σ b Lb)

/-- A comparison after a morphism commutes with one before. -/
def Commutes : Prop :=
  ∀ (g : Mor l m) (X : Fin l' → A),
    (preApp γ (g.comp h)).app X ≫ (postApp θ g).app (Lb.obj X) =
      (valCast σ (Mor.comp_assoc b g h).symm).app X ≫ (postApp θ (b.comp g)).app X ≫
        L.map ((preApp γ g).app X)

end Apps

variable (σ) (ψ : σ.oneDisc whole ≅ 𝟭 A)

/-- The value at a morphism given a comparison before it. -/
def genAt {b : Mor l m} {Lb : (Fin l → A) ⥤ (Fin m → A)} (γ : PreIso σ b Lb) :
    valAt σ b ≅ Lb :=
  eqToIso (congrArg (valAt σ) (Mor.comp_id b).symm) ≪≫ (γ m).app ⟨Mor.id m⟩ ≪≫
    Functor.isoWhiskerLeft _ (idAt σ ψ m) ≪≫ Functor.rightUnitor _

/-- Comparisons after a morphism fixed at the identity and commuting with the generators. -/
structure IsSubstitution {h : Mor m n} {L : (Fin m → A) ⥤ (Fin n → A)} (θ : PostIso σ h L)
    (e : valAt σ h ≅ L) : Prop where
  atId : ∀ X : Fin m → A, (postApp θ (Mor.id m)).app X ≫ L.map ((idAt σ ψ m).hom.app X) =
    (valCast σ (Mor.id_comp h)).app X ≫ e.hom.app X
  inert : ∀ {l' l : ℕ} (p : Fin l' → Option (Fin l)) (hp : Mor.IsInert p),
    Commutes θ (b := Mor.inert p hp) (Lb := inertLabel p hp) fun _ => inertIso σ p hp
  pair : ∀ {r : ℕ}, Commutes θ (b := pairMor r) (Lb := DiscTuple.merge A r) fun _ => pairIso σ r
  drop : ∀ {r : ℕ}, Commutes θ (b := dropMor r) (Lb := DiscTuple.addUnit A r) fun _ => dropIso σ r

variable {σ ψ}

section Unique

variable {h : Mor m n} {L : (Fin m → A) ⥤ (Fin n → A)} {e : valAt σ h ≅ L}

/-- Agreement passes through a generator. -/
theorem Commutes.eq_comp {b : Mor l' l} {Lb : (Fin l' → A) ⥤ (Fin l → A)} {γ : PreIso σ b Lb}
    {θ θ' : PostIso σ h L} (hθ : Commutes θ γ) (hθ' : Commutes θ' γ) (g : Mor l m)
    (hg : postApp θ g = postApp θ' g) : postApp θ (b.comp g) = postApp θ' (b.comp g) := by
  ext X : 2
  have h₁ := (hθ g X).symm.trans ((congrArg (fun t => _ ≫ t.app _) hg).trans (hθ' g X))
  exact (cancel_mono (L.map ((preApp γ g).app X))).1 ((cancel_epi _).1 h₁)

/-- There is at most one. -/
theorem IsSubstitution.unique {θ θ' : PostIso σ h L} (hθ : IsSubstitution σ ψ θ e)
    (hθ' : IsSubstitution σ ψ θ' e) (g : Mor l m) : postApp θ g = postApp θ' g := by
  revert n h L e θ θ' hθ hθ'
  refine Mor.induction (P := fun {l m} g => ∀ {n : ℕ} {h : Mor m n}
    {L : (Fin m → A) ⥤ (Fin n → A)} {e : valAt σ h ≅ L} {θ θ' : PostIso σ h L},
      IsSubstitution σ ψ θ e → IsSubstitution σ ψ θ' e → postApp θ g = postApp θ' g)
    (fun m n h L e θ θ' hθ hθ' => ?_) (fun {l m f g} hfg hf n h L e θ θ' hθ hθ' => ?_)
    (fun p hp f hf _ _ _ _ _ _ hθ hθ' => (hθ.inert p hp).eq_comp (hθ'.inert p hp) f (hf hθ hθ'))
    (fun f hf _ _ _ _ _ _ hθ hθ' => hθ.pair.eq_comp hθ'.pair f (hf hθ hθ'))
    (fun f hf _ _ _ _ _ _ hθ hθ' => hθ.drop.eq_comp hθ'.drop f (hf hθ hθ')) g
  · ext X : 2
    exact (cancel_mono (L.map ((idAt σ ψ m).hom.app X))).1 ((hθ.atId X).trans (hθ'.atId X).symm)
  · ext X : 2
    obtain ⟨δ⟩ := hfg
    refine (cancel_epi ((valPath σ (Mor.pathPost δ h)).app X)).1 ?_
    rw [postApp_path, postApp_path, hf hθ hθ']

/-- At a generator it is the comparison of that generator. -/
theorem IsSubstitution.at_gen {θ : PostIso σ h L} (hθ : IsSubstitution σ ψ θ e) {b : Mor l m}
    {Lb : (Fin l → A) ⥤ (Fin m → A)} {γ : PreIso σ b Lb} (hb : Commutes θ γ) (X : Fin l → A) :
    (postApp θ b).app X ≫ L.map ((genAt σ ψ γ).hom.app X) =
      (preApp γ h).app X ≫ e.hom.app (Lb.obj X) := by
  have hg : (genAt σ ψ γ).hom.app X = (valCast σ (Mor.comp_id b).symm).app X ≫
      (preApp γ (Mor.id m)).app X ≫ (idAt σ ψ m).hom.app (Lb.obj X) :=
    (show (genAt σ ψ γ).hom.app X = (valCast σ (Mor.comp_id b).symm).app X ≫
      (preApp γ (Mor.id m)).app X ≫ (idAt σ ψ m).hom.app (Lb.obj X) ≫ 𝟙 _ from rfl).trans
        (congrArg (_ ≫ _ ≫ ·) (Category.comp_id _))
  rw [hg]
  exact atId_gen_key L _ _ _ _ _ _ _ _ _ _
    ((valCast σ (congrArg b.comp (Mor.id_comp h))).app X) _ _
    (postApp_congr θ (Mor.comp_id b).symm X)
    (hb (Mor.id m) X) (hθ.atId (Lb.obj X)) (preApp_congr γ (Mor.id_comp h) X)
    (valCast_comp σ _ _ _ X)

end Unique

section Convert

variable {h : Mor m n} {L L' : (Fin m → A) ⥤ (Fin n → A)}

/-- A change of the functor after. -/
def PostIso.convert (θ : PostIso σ h L) (e : L ≅ L') : PostIso σ h L' := fun l =>
  θ l ≪≫ Functor.isoWhiskerLeft _ ((Functor.whiskeringRight _ _ _).mapIso e)

theorem postApp_convert (θ : PostIso σ h L) (e : L ≅ L') (g : Mor l m) (X : Fin l → A) :
    (postApp (θ.convert e) g).app X =
      (postApp θ g).app X ≫ e.hom.app (((valAt σ g)).obj X) :=
  rfl

theorem Commutes.convert {b : Mor l' l} {Lb : (Fin l' → A) ⥤ (Fin l → A)} {γ : PreIso σ b Lb}
    {θ : PostIso σ h L} (hθ : Commutes θ γ) (e : L ≅ L') : Commutes (θ.convert e) γ := fun g X => by
  rw [postApp_convert, postApp_convert, reassoc_of% hθ g X]
  simp

theorem IsSubstitution.convert {θ : PostIso σ h L} {e₀ : valAt σ h ≅ L}
    (hθ : IsSubstitution σ ψ θ e₀) (e : L ≅ L') {e₁ : valAt σ h ≅ L'} (he : e₁ = e₀ ≪≫ e) :
    IsSubstitution σ ψ (θ.convert e) e₁ where
  atId X := by
    subst he
    rw [postApp_convert, Category.assoc, ← e.hom.naturality, reassoc_of% hθ.atId X]
    rfl
  inert p hp := (hθ.inert p hp).convert e
  pair := hθ.pair.convert e
  drop := hθ.drop.convert e

end Convert

section Trans

variable {a : Mor j m} {h : Mor m n} {La : (Fin j → A) ⥤ (Fin m → A)}
  {L : (Fin m → A) ⥤ (Fin n → A)} {L' : (Fin j → A) ⥤ (Fin n → A)}

/-- The comparison after a composite, at one morphism and tuple. -/
def transApp (θa : PostIso σ a La) (θh : PostIso σ h L) (e : La ⋙ L ≅ L') (g : Mor l j)
    (X : Fin l → A) : (valAt σ (g.comp (a.comp h))).obj X ≅ L'.obj ((valAt σ g).obj X) :=
  asIso ((valCast σ (Mor.comp_assoc g a h).symm).app X) ≪≫
    asIso ((postApp θh (g.comp a)).app X) ≪≫ L.mapIso (asIso ((postApp θa g).app X)) ≪≫
      e.app ((valAt σ g).obj X)

theorem transApp_hom (θa : PostIso σ a La) (θh : PostIso σ h L) (e : La ⋙ L ≅ L') (g : Mor l j)
    (X : Fin l → A) : (transApp θa θh e g X).hom =
      (valCast σ (Mor.comp_assoc g a h).symm).app X ≫
        (postApp θh (g.comp a)).app X ≫ L.map ((postApp θa g).app X) ≫
          e.hom.app ((valAt σ g).obj X) :=
  rfl

/-- The comparison after a composite. -/
def PostIso.trans (θa : PostIso σ a La) (θh : PostIso σ h L) (e : La ⋙ L ≅ L') :
    PostIso σ (a.comp h) L' := fun l =>
  NatIso.ofComponents (fun g => NatIso.ofComponents
    (fun X => transApp θa θh e g.as X)
    fun {X Y} f => by
      have h₁ := (valCast σ (Mor.comp_assoc g.as a h).symm).naturality f
      have h₂ := (postApp θh (g.as.comp a)).naturality f
      have h₃ := congrArg L.map ((postApp θa g.as).naturality f)
      have h₄ := e.hom.naturality ((valAt σ g.as).map f)
      simp only [Functor.comp_map, Functor.map_comp] at h₁ h₂ h₃ h₄
      show (valAt σ (g.as.comp (a.comp h))).map f ≫ _ = _ ≫ L'.map ((valAt σ g.as).map f)
      rw [transApp_hom, transApp_hom]
      simp [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄])
    (by
      rintro ⟨g⟩ ⟨g'⟩ δ
      induction δ using Quotient.inductionOn with
      | h δ =>
        refine NatTrans.ext (funext fun X => ?_)
        change Path g g' at δ
        have h₁ := valPath_congr σ (Mor.pathPost δ (a.comp h))
          (Mor.pathPost (Mor.pathPost δ a) h)
          (fun t => (Mor.comp_assoc (δ t) a h).symm) (Mor.comp_assoc g a h).symm
          (Mor.comp_assoc g' a h)
        have h₂ := postApp_path θh (Mor.pathPost δ a) X
        have h₃ := congrArg L.map (postApp_path θa δ X)
        have h₄ := e.hom.naturality ((valPath σ δ).app X)
        simp only [Functor.comp_map, Functor.map_comp] at h₂ h₃ h₄
        show (valPath σ (Mor.pathPost δ (a.comp h))).app X ≫ _ =
          _ ≫ L'.map ((valPath σ δ).app X)
        show _ ≫ (transApp θa θh e g' X).hom = (transApp θa θh e g X).hom ≫ _
        rw [transApp_hom, transApp_hom]
        simp [h₁, valCast, reassoc_of% h₂, reassoc_of% h₃, h₄])

theorem postApp_trans (θa : PostIso σ a La) (θh : PostIso σ h L) (e : La ⋙ L ≅ L') (g : Mor l j)
    (X : Fin l → A) : (postApp (θa.trans θh e) g).app X =
      (valCast σ (Mor.comp_assoc g a h).symm).app X ≫
        (postApp θh (g.comp a)).app X ≫ L.map ((postApp θa g).app X) ≫
          e.hom.app ((valAt σ g).obj X) :=
  transApp_hom θa θh e g X

theorem Commutes.trans {b : Mor l' l} {Lb : (Fin l' → A) ⥤ (Fin l → A)} {γ : PreIso σ b Lb}
    {θa : PostIso σ a La} {θh : PostIso σ h L} (ha : Commutes θa γ) (hh : Commutes θh γ)
    (e : La ⋙ L ≅ L') : Commutes (θa.trans θh e) γ := fun g X => by
  have h₁ := preApp_congr γ (Mor.comp_assoc g a h).symm X
  have h₂ := hh (g.comp a) X
  have h₃ := congrArg L.map (ha g X)
  have h₄ := postApp_congr θh (Mor.comp_assoc b g a).symm X
  have h₅ := e.hom.naturality ((preApp γ g).app X)
  simp only [Functor.comp_obj, Functor.comp_map, Functor.map_comp] at h₁ h₂ h₃ h₄ h₅
  rw [postApp_trans, postApp_trans, ← reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃,
    ← reassoc_of% h₄]
  simp [h₅, valCast]

/-- They compose. -/
theorem IsSubstitution.trans {θa : PostIso σ a (valAt σ a)} {θh : PostIso σ h (valAt σ h)}
    (ha : IsSubstitution σ ψ θa (Iso.refl _)) (hh : IsSubstitution σ ψ θh (Iso.refl _)) :
    IsSubstitution σ ψ (θa.trans θh (postAppIso θh a).symm) (Iso.refl (valAt σ (a.comp h))) where
  atId X := by
    rw [postApp_trans]
    exact (atId_trans_key (valAt σ h) _ _ _ _ _ _ _ ((postAppIso θh a).inv.app X)
      ((postAppIso θh a).hom.app X) _ _ ((postAppIso θh a).inv.naturality ((idAt σ ψ j).hom.app X))
      ((ha.atId X).trans (Category.comp_id _)) (postApp_congr θh (Mor.id_comp a) X)
      ((postAppIso θh a).hom_inv_id_app X) (valCast_comp σ _ _ _ X)).trans
        (Category.comp_id _).symm
  inert p hp := (ha.inert p hp).trans (hh.inert p hp) _
  pair := ha.pair.trans hh.pair _
  drop := ha.drop.trans hh.drop _

end Trans

section Move

variable {h h' : Mor m n} {L : (Fin m → A) ⥤ (Fin n → A)}

/-- The comparison carried along a path. -/
def PostIso.move (γ : Path h h') (θ : PostIso σ h L) : PostIso σ h' L := fun l =>
  NatIso.ofComponents
    (fun g => (asIso (valPath σ (Mor.pathPre g.as γ))).symm ≪≫ (θ l).app g)
    (by
      rintro ⟨g⟩ ⟨g'⟩ δ
      induction δ using Quotient.inductionOn with
      | h δ =>
        have h₁ := valPath_interchange σ δ γ
        show valPath σ (Mor.pathPost δ h') ≫
            inv (valPath σ (Mor.pathPre g' γ)) ≫ postApp θ g' =
          (inv (valPath σ (Mor.pathPre g γ)) ≫ postApp θ g) ≫
            Functor.whiskerRight (valPath σ δ) L
        rw [Category.assoc, IsIso.eq_inv_comp, ← reassoc_of% h₁, IsIso.hom_inv_id_assoc]
        exact (θ l).hom.naturality (X := ⟨g⟩) (Y := ⟨g'⟩) (Path.Homotopic.Quotient.mk δ))

theorem postApp_move (γ : Path h h') (θ : PostIso σ h L) (g : Mor l m) :
    postApp (θ.move γ) g = inv (valPath σ (Mor.pathPre g γ)) ≫ postApp θ g :=
  rfl

theorem Commutes.move {b : Mor l' l} {Lb : (Fin l' → A) ⥤ (Fin l → A)} {γ : PreIso σ b Lb}
    {θ : PostIso σ h L} (hθ : Commutes θ γ) (π : Path h h') : Commutes (θ.move π) γ := fun g X => by
  have h₁ := preApp_path γ (Mor.pathPre g π) X
  have h₂ := valPath_congr σ (Mor.pathPre b (Mor.pathPre g π))
    (Mor.pathPre (b.comp g) π) (fun t => (Mor.comp_assoc b g (π t)).symm)
    (Mor.comp_assoc b g h).symm (Mor.comp_assoc b g h')
  rw [h₂] at h₁
  simp only [NatTrans.comp_app] at h₁
  rw [postApp_move, postApp_move, NatTrans.comp_app, NatTrans.comp_app, NatIso.isIso_inv_app,
    NatIso.isIso_inv_app,
    ← cancel_epi ((valPath σ (Mor.pathPre (b.comp g) π)).app X ≫
      (valCast σ (Mor.comp_assoc b g h')).app X),
    ← cancel_epi ((valCast σ (Mor.comp_assoc b g h).symm).app X)]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, IsIso.hom_inv_id_assoc, hθ g X]
  simp [valCast]

/-- They follow paths. -/
theorem IsSubstitution.move {θ : PostIso σ h L} {e : valAt σ h ≅ L}
    (hθ : IsSubstitution σ ψ θ e) (γ : Path h h') :
    IsSubstitution σ ψ (θ.move γ) ((asIso (valPath σ γ)).symm ≪≫ e) where
  atId X := by
    have h₁ := valPath_congr σ (Mor.pathPre (Mor.id m) γ) γ
      (fun t => Mor.id_comp (γ t)) (Mor.id_comp h) (Mor.id_comp h').symm
    rw [postApp_move, NatTrans.comp_app, NatIso.isIso_inv_app, Category.assoc, hθ.atId X]
    simp [h₁, valCast]
  inert p hp := (hθ.inert p hp).move γ
  pair := hθ.pair.move γ
  drop := hθ.drop.move γ

end Move

end FactorizationHomology.Bridge.HalfPlane

end
