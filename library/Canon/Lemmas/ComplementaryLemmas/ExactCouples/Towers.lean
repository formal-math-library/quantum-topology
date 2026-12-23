import Canon.AlgebraicTopology.AdamsSpectralSequence.Basic.CoupleMap

/-!
# Maps of towers and maps of exact couples

A map between two towers of distinguished triangles induces a map of degree `0` between their exact
couples, for every homological functor.
-/

universe w v u

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace ComplementaryLemmas.CoupleMap

/-- A map of exact couples of degree `0`, given by maps `D^{s,n}(X) → D^{s,n}(Y)` and
`E^{s,n}(X) → E^{s,n}(Y)`. -/
def ofDegreeZero {X Y : ExactCouple.{w}} (D : ∀ s n, X.D s n ⟶ Y.D s n)
    (E : ∀ s n, X.E s n ⟶ Y.E s n)
    (hi : ∀ s₀ s₁ h n, X.i s₀ s₁ h n ≫ D s₀ n = D s₁ n ≫ Y.i s₀ s₁ h n)
    (hj : ∀ s n, X.j s n ≫ E s n = D s n ≫ Y.j s n)
    (hk : ∀ s₀ s₁ h n₀ n₁ h',
      X.k s₀ s₁ h n₀ n₁ h' ≫ D s₁ n₁ = E s₀ n₀ ≫ Y.k s₀ s₁ h n₀ n₁ h') : CoupleMap X Y 0 where
  D s n _ hm := D s n ≫ eqToHom (congrArg (Y.D s) ((add_zero n).symm.trans hm))
  E s n _ hm := E s n ≫ eqToHom (congrArg (Y.E s) ((add_zero n).symm.trans hm))
  i_comp s₀ s₁ h n m hm := by
    obtain rfl : n = m := (add_zero n).symm.trans hm
    simpa using hi s₀ s₁ h n
  j_comp s n m hm := by
    obtain rfl : n = m := (add_zero n).symm.trans hm
    simpa using hj s n
  k_comp s₀ s₁ h n₀ n₁ hn m₀ m₁ hm h₀ h₁ := by
    obtain rfl : n₀ = m₀ := (add_zero n₀).symm.trans h₀
    obtain rfl : n₁ = m₁ := (add_zero n₁).symm.trans h₁
    simpa using hk s₀ s₁ h n₀ n₁ hn

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {T T' : TriangleTower C}

/-- The map of exact couples induced by a map of towers `u : Y_s → Y'_s`, `v : K_s → K'_s`. -/
def ofTower (u : ∀ s, T.Y s ⟶ T'.Y s) (v : ∀ s, T.K s ⟶ T'.K s)
    (ha : ∀ s₀ s₁ h, T.a s₀ s₁ h ≫ u s₀ = u s₁ ≫ T'.a s₀ s₁ h)
    (hb : ∀ s, T.b s ≫ v s = u s ≫ T'.b s)
    (hc : ∀ s₀ s₁ h, T.c s₀ s₁ h ≫ (u s₁)⟦(1 : ℤ)⟧' = v s₀ ≫ T'.c s₀ s₁ h)
    (F : C ⥤ AddCommGrpCat.{w}) [F.IsHomological] [F.ShiftSequence ℤ] :
    CoupleMap (T.exactCouple F) (T'.exactCouple F) 0 :=
  ofDegreeZero (fun s n => (F.shift n).map (u s)) (fun s n => (F.shift n).map (v s))
    (fun s₀ s₁ h _ => (Functor.map_comp _ _ _).symm.trans ((congrArg _ (ha s₀ s₁ h)).trans
      (Functor.map_comp _ _ _)))
    (fun s _ => (Functor.map_comp _ _ _).symm.trans ((congrArg _ (hb s)).trans
      (Functor.map_comp _ _ _)))
    fun s₀ s₁ h n₀ n₁ h' =>
      (F.homologySequenceδ_naturality (Triangle.mk (T.a s₀ s₁ h) (T.b s₀) (T.c s₀ s₁ h))
        (Triangle.mk (T'.a s₀ s₁ h) (T'.b s₀) (T'.c s₀ s₁ h))
        { hom₁ := u s₁, hom₂ := u s₀, hom₃ := v s₀, comm₁ := ha s₀ s₁ h, comm₂ := hb s₀,
          comm₃ := hc s₀ s₁ h } n₀ n₁ h').symm

end ComplementaryLemmas.CoupleMap
