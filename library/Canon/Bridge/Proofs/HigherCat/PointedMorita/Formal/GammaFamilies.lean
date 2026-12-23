import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaFibred

/-!
# Families and their restrictions

For a family of categories over `SegalGamma × K` with Segal equivalences, families of objects
over `(⟨1⟩, n)` restrict along maps of `K` and concatenate. An arrow between totals is compared
with one over another object of `K` by squares whose other sides come from arrows of lifts.
Restriction of arrows of totals is the unique such square.

## Main definitions

* `HigherCat.GammaFibred.Fam.res`, `HigherCat.GammaFibred.Fam.append`
* `HigherCat.GammaFibred.Fam.IsSquare`: squares of arrows of totals.
* `HigherCat.GammaFibred.Fam.resHom`: restriction of arrows of totals.
* `HigherCat.GammaFibred.Mor`: arrows of totals with their ends.
-/

universe u

open CategoryTheory

namespace HigherCat.GammaFibred

variable {K : Type} [Category.{0} K] {P : SegalGamma × K ⥤ Cat.{u, u}}
  (hP : HasSegalEquivalences P)

namespace Fam

variable {n m l : K}

/-- Arrows of totals of equal arrows of lifts are equal. -/
theorem onTotal_congr {X : Fam P n} {Y : Fam P m} {h h' : X.lift hP ⟶ Y.lift hP}
    {θ θ' : n ⟶ m} (hh : IsFull hP h θ) (hh' : IsFull hP h' θ') (e : h = h') :
    onTotal hP hh = onTotal hP hh' := by
  subst e
  obtain rfl : θ = θ' := hh.2.symm.trans hh'.2
  rfl

/-- Identities are full. -/
theorem isFull_id (X : Fam P n) : IsFull hP (𝟙 (X.lift hP)) (𝟙 n) :=
  ⟨Category.id_comp _, rfl⟩

/-- The arrow of totals of an identity. -/
theorem onTotal_id (X : Fam P n) : onTotal hP (isFull_id hP X) = 𝟙 _ :=
  (onTotal_unique hP _ rfl (by rw [Category.comp_id, Category.id_comp])).symm

/-- Identifications are full. -/
theorem isFull_eqToHom {X Y : Fam P n} (h : X = Y) :
    IsFull hP (eqToHom (congrArg (lift hP) h)) (𝟙 n) := by
  subst h
  exact isFull_id hP X

/-- An arrow of the fibre between totals given by a full arrow of lifts over an identity. -/
noncomputable def totalHom {X Y : Fam P n} {h : X.lift hP ⟶ Y.lift hP}
    (hh : IsFull hP h (𝟙 n)) : X.total hP ⟶ Y.total hP :=
  (exists_vert_eq (onTotal hP hh) (onTotal_base hP hh)).choose

/-- The vertical arrow of an arrow of totals. -/
theorem vert_totalHom {X Y : Fam P n} {h : X.lift hP ⟶ Y.lift hP} (hh : IsFull hP h (𝟙 n)) :
    vert (totalHom hP hh) = onTotal hP hh :=
  (exists_vert_eq (onTotal hP hh) (onTotal_base hP hh)).choose_spec

/-- The arrow of totals of a cocartesian arrow over an identity is invertible. -/
theorem isIso_totalHom {X Y : Fam P n} {h : X.lift hP ⟶ Y.lift hP} (hh : IsFull hP h (𝟙 n))
    (hc : IsCocart h) : IsIso (totalHom hP hh) :=
  (isCocart_vert_iff _).1 (by rw [vert_totalHom]; exact isCocart_onTotal hP hh hc)

/-- Arrows of totals compose in the fibre. -/
theorem totalHom_comp {X Y W : Fam P n} {h : X.lift hP ⟶ Y.lift hP}
    {h' : Y.lift hP ⟶ W.lift hP} {k : X.lift hP ⟶ W.lift hP} (hh : IsFull hP h (𝟙 n))
    (hh' : IsFull hP h' (𝟙 n)) (hk : IsFull hP k (𝟙 n)) (e : h ≫ h' = k) :
    totalHom hP hh ≫ totalHom hP hh' = totalHom hP hk :=
  vert_injective (by
    rw [vert_comp, vert_totalHom, vert_totalHom, vert_totalHom, onTotal_comp]
    exact onTotal_congr hP _ _ e)

section Entrywise

variable {k : ℕ} {x : Fin k → P.obj (((1 : ℕ) : SegalGamma), n)}
  {y : Fin k → P.obj (((1 : ℕ) : SegalGamma), m)} {θ : n ⟶ m}
  (e : ∀ a, pt P 1 n (x a) ⟶ pt P 1 m (y a)) (he : ∀ a, (e a).base = hom₂ (𝟙 _) θ)

/-- The arrow of lifts of arrows between the entries. -/
noncomputable def entrywise : (⟨k, x⟩ : Fam P n).lift hP ⟶ (⟨k, y⟩ : Fam P m).lift hP :=
  toLift hP (hom₂ (𝟙 _) θ) (fun a => (⟨k, x⟩ : Fam P n).proj hP a ≫ e a) fun a => by
    rw [Grothendieck.comp_base, proj_base hP, he a]
    exact Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp θ).trans (Category.comp_id θ).symm)

/-- The entries of an entrywise arrow. -/
@[reassoc]
theorem entrywise_proj (a : Fin k) :
    entrywise hP e he ≫ (⟨k, y⟩ : Fam P m).proj hP a = (⟨k, x⟩ : Fam P n).proj hP a ≫ e a :=
  toLift_proj hP (X := (⟨k, y⟩ : Fam P m)) _ _ _ a

/-- The base of an entrywise arrow. -/
theorem entrywise_base : (entrywise hP e he).base = hom₂ (𝟙 _) θ :=
  toLift_base hP (X := (⟨k, y⟩ : Fam P m)) _ _ _

/-- An entrywise arrow is full. -/
theorem isFull_entrywise : IsFull hP (entrywise hP e he) θ := by
  refine ⟨?_, congrArg Prod.snd (entrywise_base hP e he)⟩
  exact (congrArg (fun b => CategoryStruct.comp b (SegalGamma.foldMorphism k))
    (congrArg Prod.fst (entrywise_base hP e he))).trans (Category.id_comp _)

/-- An entrywise arrow of cocartesian arrows is cocartesian. -/
theorem isCocart_entrywise (hc : ∀ a, IsCocart (e a)) : IsCocart (entrywise hP e he) :=
  isCocart_of_proj hP fun a => by
    rw [entrywise_proj]
    exact (isCocart_proj hP (⟨k, x⟩ : Fam P n) a).comp (hc a)

end Entrywise

/-- The restriction of a family along a map of `K`. -/
abbrev res (θ : n ⟶ m) (X : Fam P n) : Fam P m :=
  ⟨X.len, fun a => (P.map (hom₂ (𝟙 _) θ)).toFunctor.obj (X.obj a)⟩

/-- The arrow from a lift to the lift of the restriction. -/
noncomputable def resArr (θ : n ⟶ m) (X : Fam P n) : X.lift hP ⟶ (X.res θ).lift hP :=
  entrywise hP (x := X.obj) (y := (X.res θ).obj) (fun _ => push (hom₂ (𝟙 _) θ) _) fun _ => rfl

/-- The entries of the arrow of a restriction. -/
theorem resArr_proj (θ : n ⟶ m) (X : Fam P n) (a : Fin X.len) :
    resArr hP θ X ≫ (X.res θ).proj hP a =
      X.proj hP a ≫ push (hom₂ (𝟙 _) θ) (X.obj a) :=
  entrywise_proj hP (x := X.obj) (y := (X.res θ).obj) _ _ a

/-- The arrow of a restriction is full. -/
theorem isFull_resArr (θ : n ⟶ m) (X : Fam P n) : IsFull hP (resArr hP θ X) θ :=
  isFull_entrywise hP (x := X.obj) (y := (X.res θ).obj) _ _

/-- The arrow of a restriction is cocartesian. -/
theorem isCocart_resArr (θ : n ⟶ m) (X : Fam P n) : IsCocart (resArr hP θ X) :=
  isCocart_entrywise hP (x := X.obj) (y := (X.res θ).obj) _ _ fun _ => isCocart_push _ _

/-- Squares of arrows of totals over arrows of lifts. -/
def IsSquare {X X' : Fam P n} {Y Y' : Fam P m} {α : X.lift hP ⟶ Y.lift hP}
    {α' : X'.lift hP ⟶ Y'.lift hP} {θ : n ⟶ m} (hα : IsFull hP α θ) (hα' : IsFull hP α' θ)
    (f : X.total hP ⟶ X'.total hP) (g : Y.total hP ⟶ Y'.total hP) : Prop :=
  vert f ≫ onTotal hP hα' = onTotal hP hα ≫ vert g

section Square

variable {X X' X'' : Fam P n} {Y Y' Y'' : Fam P m} {W W' : Fam P l}
  {α : X.lift hP ⟶ Y.lift hP} {α' : X'.lift hP ⟶ Y'.lift hP}
  {α'' : X''.lift hP ⟶ Y''.lift hP} {θ : n ⟶ m} {hα : IsFull hP α θ} {hα' : IsFull hP α' θ}
  {hα'' : IsFull hP α'' θ}

/-- Squares of identities. -/
theorem isSquare_id (hα : IsFull hP α θ) : IsSquare hP hα hα (𝟙 _) (𝟙 _) := by
  rw [IsSquare, vert_id, vert_id, Category.id_comp, Category.comp_id]

/-- Squares stack along composition. -/
theorem IsSquare.comp {f : X.total hP ⟶ X'.total hP} {f' : X'.total hP ⟶ X''.total hP}
    {g : Y.total hP ⟶ Y'.total hP} {g' : Y'.total hP ⟶ Y''.total hP}
    (h : IsSquare hP hα hα' f g) (h' : IsSquare hP hα' hα'' f' g') :
    IsSquare hP hα hα'' (f ≫ f') (g ≫ g') := by
  unfold IsSquare at h h' ⊢
  rw [vert_comp, vert_comp, Category.assoc, h', reassoc_of% h]

/-- Squares paste along composition of arrows of lifts. -/
theorem IsSquare.paste {β : Y.lift hP ⟶ W.lift hP} {β' : Y'.lift hP ⟶ W'.lift hP} {φ : m ⟶ l}
    {hβ : IsFull hP β φ} {hβ' : IsFull hP β' φ} {f : X.total hP ⟶ X'.total hP}
    {g : Y.total hP ⟶ Y'.total hP} {k : W.total hP ⟶ W'.total hP}
    (h : IsSquare hP hα hα' f g) (h' : IsSquare hP hβ hβ' g k) :
    IsSquare hP (hα.comp hP hβ) (hα'.comp hP hβ') f k := by
  unfold IsSquare at h h' ⊢
  rw [← onTotal_comp hP hα hβ, ← onTotal_comp hP hα' hβ', reassoc_of% h, h', Category.assoc]

/-- The fourth side of a square over a cocartesian arrow is unique. -/
theorem IsSquare.unique (hc : IsCocart α) {f : X.total hP ⟶ X'.total hP}
    {g g' : Y.total hP ⟶ Y'.total hP} (h : IsSquare hP hα hα' f g)
    (h' : IsSquare hP hα hα' f g') : g = g' :=
  vert_injective (hom_ext_of_isCocart (isCocart_onTotal hP hα hc) rfl (h.symm.trans h'))

/-- Every arrow of totals is the first side of a square over a cocartesian arrow. -/
theorem exists_isSquare (hα : IsFull hP α θ) (hα' : IsFull hP α' θ) (hc : IsCocart α)
    (f : X.total hP ⟶ X'.total hP) : ∃ g, IsSquare hP hα hα' f g := by
  obtain ⟨h, hb, e⟩ := exists_factor (isCocart_onTotal hP hα hc) (vert f ≫ onTotal hP hα')
    (𝟙 _) (by
      rw [Grothendieck.comp_base, vert_base, onTotal_base, onTotal_base]
      exact (Category.id_comp _).trans (Category.comp_id _).symm)
  obtain ⟨g, rfl⟩ := exists_vert_eq h hb
  exact ⟨g, e.symm⟩

end Square

/-- The restriction of an arrow of totals. -/
noncomputable def resHom (θ : n ⟶ m) {X X' : Fam P n} (f : X.total hP ⟶ X'.total hP) :
    (X.res θ).total hP ⟶ (X'.res θ).total hP :=
  (exists_isSquare hP (isFull_resArr hP θ X) (isFull_resArr hP θ X')
    (isCocart_resArr hP θ X) f).choose

/-- The square of a restriction. -/
theorem isSquare_resHom (θ : n ⟶ m) {X X' : Fam P n} (f : X.total hP ⟶ X'.total hP) :
    IsSquare hP (isFull_resArr hP θ X) (isFull_resArr hP θ X') f (resHom hP θ f) :=
  (exists_isSquare hP (isFull_resArr hP θ X) (isFull_resArr hP θ X')
    (isCocart_resArr hP θ X) f).choose_spec

/-- Restriction of an identity. -/
theorem resHom_id (θ : n ⟶ m) (X : Fam P n) : resHom hP θ (𝟙 (X.total hP)) = 𝟙 _ :=
  (isSquare_resHom hP θ _).unique hP (isCocart_resArr hP θ X) (isSquare_id hP _)

/-- Restriction of a composite. -/
theorem resHom_comp (θ : n ⟶ m) {X X' X'' : Fam P n} (f : X.total hP ⟶ X'.total hP)
    (g : X'.total hP ⟶ X''.total hP) :
    resHom hP θ (f ≫ g) = resHom hP θ f ≫ resHom hP θ g :=
  (isSquare_resHom hP θ _).unique hP (isCocart_resArr hP θ X)
    ((isSquare_resHom hP θ f).comp hP (isSquare_resHom hP θ g))

/-- The restriction along an identity. -/
theorem res_id (X : Fam P n) : X.res (𝟙 n) = X :=
  ext' rfl fun a => congrArg
    (fun F : P.obj (((1 : ℕ) : SegalGamma), n) ⟶ P.obj (((1 : ℕ) : SegalGamma), n) =>
      F.toFunctor.obj (X.obj a)) (P.map_id _)

/-- Restrictions compose. -/
theorem res_res (θ : n ⟶ m) (ψ : m ⟶ l) (X : Fam P n) : (X.res θ).res ψ = X.res (θ ≫ ψ) :=
  ext' rfl fun a => congrArg
    (fun F : P.obj (((1 : ℕ) : SegalGamma), n) ⟶ P.obj (((1 : ℕ) : SegalGamma), l) =>
      F.toFunctor.obj (X.obj a))
    ((P.map_comp (hom₂ (𝟙 _) θ) (hom₂ (𝟙 _) ψ)).symm.trans
      (congrArg P.map (Prod.ext (Category.comp_id _) rfl)))

end Fam

/-- An arrow between the totals of two families, with its ends. -/
structure Mor (n : K) : Type u where
  /-- The first end. -/
  src : Fam P n
  /-- The second end. -/
  tgt : Fam P n
  /-- The arrow. -/
  hom : src.total hP ⟶ tgt.total hP

namespace Mor

variable {n m : K}

/-- Two arrows which are fourth sides of squares with one first side are equal. -/
theorem ext_of_isSquare {f g : Mor hP n} {X X' : Fam P m} {α : X.lift hP ⟶ f.src.lift hP}
    {α' : X'.lift hP ⟶ f.tgt.lift hP} {β : X.lift hP ⟶ g.src.lift hP}
    {β' : X'.lift hP ⟶ g.tgt.lift hP} {θ θ' : m ⟶ n} {hα : Fam.IsFull hP α θ}
    {hα' : Fam.IsFull hP α' θ} {hβ : Fam.IsFull hP β θ'} {hβ' : Fam.IsFull hP β' θ'}
    (hc : IsCocart α) {f₀ : X.total hP ⟶ X'.total hP}
    (sf : Fam.IsSquare hP hα hα' f₀ f.hom) (sg : Fam.IsSquare hP hβ hβ' f₀ g.hom)
    (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (es : α ≫ eqToHom (congrArg (Fam.lift hP) hs) = β)
    (et : α' ≫ eqToHom (congrArg (Fam.lift hP) ht) = β') : f = g := by
  obtain ⟨s, t, φ⟩ := f
  obtain ⟨s', t', φ'⟩ := g
  obtain rfl : s = s' := hs
  obtain rfl : t = t' := ht
  simp only [eqToHom_refl, Category.comp_id] at es et
  subst es et
  obtain rfl : θ = θ' := hα.2.symm.trans hβ.2
  exact congrArg (Mor.mk s t) (sf.unique hP hc sg)

end Mor

end HigherCat.GammaFibred
