import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.Ride

/-!
# Natural maps of lines, the others riding

A natural map into the lines of a curve in the direction `y`, by which every kept cell of its
source becomes a single cell and which carries a fold of the source to that of the curve, gives
such a natural map with the other directions riding.

## Main definitions and results

* `Canon.Planar.rideNat`, `Canon.Planar.rideNat_fold`, `Canon.Planar.rideNat_single`
-/

open CategoryTheory Opposite Simplicial

noncomputable section

namespace Canon.Planar

variable {m : ℕ} {k k₀ : MultiSimplex m} {p p' : SegalGamma} {A : SimplexCategory}

/-- The natural transformation of a family of them, one in each direction. -/
def piOverMap {Φ Φ' : ∀ i, Over (k i) ⥤ Over (k₀ i)} (ν : ∀ i, Φ i ⟶ Φ' i) :
    piOver Φ ⟶ piOver Φ' where
  app g := Over.homMk (fun i ↦ ((ν i).app (Over.mk (g.hom i))).left)
    (funext fun i ↦ Over.w ((ν i).app _))
  naturality g g' f := Over.OverMorphism.ext (funext fun i ↦ congrArg
    (fun h : (Φ i).obj (Over.mk (g.hom i)) ⟶ (Φ' i).obj (Over.mk (g'.hom i)) ↦ h.left)
    ((ν i).naturality (X := Over.mk (g.hom i)) (Y := Over.mk (g'.hom i))
      (Over.homMk (f.left i) (congrFun (Over.w f) i))))

variable (C : Curve p p' A) (r : k ⟶ k₀) (y : Fin m) (a : k y ⟶ A)

/-- A functor in the direction `y`, the maps of `r` in the others. -/
def otherFamily (Ψ : Over (k y) ⥤ Over (k₀ y)) : ∀ i, Over (k i) ⥤ Over (k₀ i) :=
  Function.update (fun i ↦ Over.map (r i)) y Ψ

variable {Ψ : Over (k y) ⥤ Over (k₀ y)} (ν : Ψ ⟶ C.lineFunctor a)

/-- A map into the lines in the direction `y`, identities in the others. -/
def rideNat : ∀ i, otherFamily r y Ψ i ⟶ rideFamily C r y a i := fun i ↦
  if h : i = y then by
    subst h
    exact eqToHom (show otherFamily r i Ψ i = Ψ from Function.update_self _ _ _) ≫ ν ≫
      eqToHom (rideFamily_self C r i a).symm
  else eqToHom ((Function.update_of_ne h _ _).trans (rideFamily_of_ne C r y a h).symm)

theorem eqToHom_app_left_val {K K₀ : SimplexCategory} {F F' : Over K ⥤ Over K₀} (e : F = F')
    (g : Over K) (u : Fin ((F.obj g).left.len + 1)) :
    (((eqToHom e).app g).left.toOrderHom u : ℕ) = u := by
  subst e
  rfl

/-- The cell coordinates on the line of the source. -/
theorem rideNat_val_self (g : Over (k y))
    (u : Fin (((otherFamily r y Ψ y).obj g).left.len + 1)) (u' : Fin ((Ψ.obj g).left.len + 1))
    (hu : (u : ℕ) = u') :
    (((rideNat C r y a ν y).app g).left.toOrderHom u : ℕ) = (ν.app g).left.toOrderHom u' := by
  have key : ∀ {F F' G G' : Over (k y) ⥤ Over (k₀ y)} (e : F = F') (e' : G' = G) (ν : F' ⟶ G')
      (u : Fin ((F.obj g).left.len + 1)) (u' : Fin ((F'.obj g).left.len + 1)), (u : ℕ) = u' →
      (((eqToHom e ≫ ν ≫ eqToHom e').app g).left.toOrderHom u : ℕ) =
        (ν.app g).left.toOrderHom u' := by
    rintro F _ G G' rfl rfl ν u u' h
    obtain rfl : u = u' := Fin.ext h
    simp
  rw [rideNat, dif_pos rfl]
  exact key _ _ ν u u' hu

theorem rideNat_val_of_ne {i : Fin m} (h : i ≠ y) (g : Over (k i))
    (u : Fin (((otherFamily r y Ψ i).obj g).left.len + 1)) :
    (((rideNat C r y a ν i).app g).left.toOrderHom u : ℕ) = u := by
  rw [rideNat, dif_neg h]
  exact eqToHom_app_left_val _ g u

theorem len_other_self (g : Over (k y)) :
    ((otherFamily r y Ψ y).obj g).left.len = (Ψ.obj g).left.len := by
  rw [otherFamily, Function.update_self]

theorem len_ride_self (g : Over (k y)) :
    ((rideFamily C r y a y).obj g).left.len = (C.lineObj (g.hom ≫ a)).len := by
  rw [rideFamily_self]
  rfl

theorem len_other_of_ne {i : Fin m} (h : i ≠ y) (g : Over (k i)) :
    ((otherFamily r y Ψ i).obj g).left.len = g.left.len := by
  rw [otherFamily, Function.update_of_ne h]
  rfl

variable {C r y a}
  (val : ∀ g : Over (k y), ℕ → Fin p.card → Option (Fin p'.card × Fin g.left.len))
  (θ : ∀ g : Over k, (levelIndex p m).obj (op ((piOver (otherFamily r y Ψ)).obj g).left) ⟶
    (levelIndex p' m).obj (op g.left))
  (hθ : ∀ (g : Over k) (c : Fin p.card)
    (j : MultiSimplex.Cell ((piOver (otherFamily r y Ψ)).obj g).left) (d : Fin p'.card)
    (t : MultiSimplex.Cell g.left),
    (θ g).toFun (finProdFinEquiv (c, finPiFinEquiv j)) =
        some (finProdFinEquiv (d, finPiFinEquiv t)) ↔
      val (Over.mk (g.hom y)) (j y) c = some (d, t y) ∧ ∀ i, i ≠ y → (t i : ℕ) = j i)

include hθ in
/-- The natural map carries the fold of its source to that of the curve. -/
theorem rideNat_fold
    (hcov : ∀ (g : Over (k y)) (c : Fin p.card) (j : Fin (C.lineObj (g.hom ≫ a)).len)
      (v : Fin p'.card × Fin g.left.len),
      (∃ i : Fin (Ψ.obj g).left.len, SegalGamma.Covers (ν.app g).left i j ∧
        val g i c = some v) ↔ C.afterValue (g.hom ≫ a) j c = some v)
    (g : Over k) :
    (levelIndex p m).map ((piOverMap (rideNat C r y a ν)).app g).left.op ≫ θ g =
      rideFoldMap C r y a g := by
  refine SegalGamma.Hom.ext (funext fun x ↦ Option.ext fun z ↦ ?_)
  obtain ⟨⟨c, w⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨j, rfl⟩ := finPiFinEquiv.surjective w
  obtain ⟨⟨d, w'⟩, rfl⟩ := finProdFinEquiv.surjective z
  obtain ⟨t, rfl⟩ := finPiFinEquiv.surjective w'
  refine Option.bind_eq_some_iff.trans (Iff.trans ?_
    (rideFoldMap_eq_some_iff C r y a g c j (d, t)).symm)
  let gy : Over (k y) := Over.mk (g.hom y)
  let jy : Fin (C.lineObj (gy.hom ≫ a)).len :=
    ⟨j y, (j y).isLt.trans_eq (len_ride_self C r y a gy)⟩
  constructor
  · rintro ⟨z', h₁, h₂⟩
    obtain ⟨⟨c', w''⟩, rfl⟩ := finProdFinEquiv.surjective z'
    obtain ⟨i', rfl⟩ := finPiFinEquiv.surjective w''
    obtain ⟨rfl, hc⟩ := (levelIndex_map_eq_some_iff _ _ _ _ _).1 h₁
    obtain ⟨hy, hne⟩ := (hθ g c' i' d t).1 h₂
    let iy : Fin (Ψ.obj gy).left.len := ⟨i' y, (i' y).isLt.trans_eq (len_other_self r y gy)⟩
    refine ⟨(hcov gy c' jy (d, t y)).1 ⟨iy, ?_, hy⟩, fun i hi ↦ ?_⟩
    · have h₁' := rideNat_val_self C r y a ν gy (i' y).castSucc iy.castSucc rfl
      have h₂' := rideNat_val_self C r y a ν gy (i' y).succ iy.succ rfl
      exact ⟨h₁'.symm.le.trans (hc y).1, (hc y).2.trans_le h₂'.le⟩
    · have h₁' := rideNat_val_of_ne C r y a ν hi (Over.mk (g.hom i)) (i' i).castSucc
      have h₂' := rideNat_val_of_ne C r y a ν hi (Over.mk (g.hom i)) (i' i).succ
      have h₃ : ((i' i : ℕ)) ≤ j i ∧ (j i : ℕ) < i' i + 1 :=
        ⟨h₁'.symm.le.trans (hc i).1, (hc i).2.trans_le h₂'.le⟩
      have := hne i hi
      show (t i : ℕ) = j i
      omega
  · rintro ⟨hy, hne⟩
    obtain ⟨iy, hcy, hvy⟩ := (hcov gy c jy (d, t y)).2 hy
    have hex : ∀ i, ∃ ii : Fin (((piOver (otherFamily r y Ψ)).obj g).left i).len,
        SegalGamma.Covers (((piOverMap (rideNat C r y a ν)).app g).left i) ii (j i) ∧
        (i = y → (ii : ℕ) = iy) ∧ (i ≠ y → (t i : ℕ) = ii) := fun i ↦ by
      rcases eq_or_ne i y with rfl | hi
      · let ii : Fin ((otherFamily r i Ψ i).obj gy).left.len :=
          ⟨iy, iy.isLt.trans_eq (len_other_self r i gy).symm⟩
        have h₁' := rideNat_val_self C r i a ν gy ii.castSucc iy.castSucc rfl
        have h₂' := rideNat_val_self C r i a ν gy ii.succ iy.succ rfl
        exact ⟨ii, ⟨h₁'.le.trans hcy.1, hcy.2.trans_le h₂'.symm.le⟩, fun _ ↦ rfl,
          fun h ↦ absurd rfl h⟩
      · let gi : Over (k i) := Over.mk (g.hom i)
        let ii : Fin ((otherFamily r y Ψ i).obj gi).left.len :=
          ⟨t i, (t i).isLt.trans_eq (len_other_of_ne r y hi gi).symm⟩
        have h₁' := rideNat_val_of_ne C r y a ν hi gi ii.castSucc
        have h₂' := rideNat_val_of_ne C r y a ν hi gi ii.succ
        have h₀ : (t i : ℕ) = j i := hne i hi
        exact ⟨ii, ⟨h₁'.le.trans h₀.le, h₀.symm.le.trans_lt
          ((Nat.lt_succ_self _).trans_le h₂'.symm.le)⟩, fun h ↦ absurd h hi, fun _ ↦ rfl⟩
    choose ii hii hy' hne' using hex
    refine ⟨_, (levelIndex_map_eq_some_iff _ c c j ii).2 ⟨rfl, hii⟩,
      (hθ g c ii d t).2 ⟨?_, hne'⟩⟩
    rw [hy' y rfl]
    exact hvy

include hθ in
/-- The natural map sends the cells which are kept onto single cells. -/
theorem rideNat_single
    (hone : ∀ (g : Over (k y)) (c : Fin p.card) (i : Fin (Ψ.obj g).left.len)
      (v : Fin p'.card × Fin g.left.len), val g i c = some v →
        ((ν.app g).left.toOrderHom i.succ : ℕ) = (ν.app g).left.toOrderHom i.castSucc + 1)
    (g : Over k) (c : Fin p.card)
    (j : MultiSimplex.Cell ((piOver (otherFamily r y Ψ)).obj g).left)
    (h : (θ g).toFun (finProdFinEquiv (c, finPiFinEquiv j)) ≠ none) (i : Fin m) :
    ((((piOverMap (rideNat C r y a ν)).app g).left i).toOrderHom (j i).succ : ℕ) =
      (((piOverMap (rideNat C r y a ν)).app g).left i).toOrderHom (j i).castSucc + 1 := by
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨⟨d, w⟩, rfl⟩ := finProdFinEquiv.surjective z
  obtain ⟨t, rfl⟩ := finPiFinEquiv.surjective w
  obtain ⟨hy, -⟩ := (hθ g c j d t).1 hz
  rcases eq_or_ne i y with rfl | hi
  · let gi : Over (k i) := Over.mk (g.hom i)
    let ii : Fin (Ψ.obj gi).left.len := ⟨j i, (j i).isLt.trans_eq (len_other_self r i gi)⟩
    exact (rideNat_val_self C r i a ν gi (j i).succ ii.succ rfl).trans
      ((hone gi c ii (d, t i) hy).trans (congrArg (· + 1)
        (rideNat_val_self C r i a ν gi (j i).castSucc ii.castSucc rfl).symm))
  · let gi : Over (k i) := Over.mk (g.hom i)
    exact (rideNat_val_of_ne C r y a ν hi gi (j i).succ).trans
      (congrArg (· + 1) (rideNat_val_of_ne C r y a ν hi gi (j i).castSucc).symm)

end Canon.Planar
