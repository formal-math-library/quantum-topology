import Canon.Lemmas.Cluster.MutationFinite.ExtensionCheck

/-!
# The extensions of the representative of type affine `E₆` by one vertex

A certificate that every nonzero extension of the representative with entries at most two in
absolute value reaches affine `E₇` or elliptic `E₆` or has an unbounded class.
-/

namespace Cluster.Quiv

/-- The part of the certificate for the new rows that begin with `[-1]`. -/
def extTreeSevenAffinePart1 : ExtTree :=
  .branch
    (.big [0, 1, 7] [1] 2 0)
    (.branch
      (.big [1, 2, 7] [1] 2 0)
      (.big [0, 1, 2, 7] [1, 2] 3 0)
      (.big [0, 1, 2, 7] [1, 2, 0, 3] 2 0)
      (.big [0, 1, 2, 7] [1, 3] 2 0)
      (.big [1, 2, 7] [2] 1 0))
    (.branch
      (.big [0, 1, 2, 7] [1, 2] 3 0)
      (.branch
        (.big [0, 3, 7] [1] 2 0)
        (.big [0, 1, 2, 3, 7] [1, 2, 3] 4 0)
        (.big [0, 1, 2, 3, 7] [1, 2, 3, 0, 4] 3 0)
        (.big [0, 1, 2, 3, 7] [1, 2, 4] 3 0)
        (.big [0, 3, 7] [2] 1 0))
      (.branch
        (.big [0, 3, 7] [1] 2 0)
        (.big [0, 1, 3, 7] [1, 2, 0, 3] 1 0)
        (.branch
          (.big [0, 3, 4, 7] [1, 2] 3 0)
          (.big [0, 1, 3, 4, 7] [1, 2, 3, 0, 4] 1 0)
          (.branch
            (.big [0, 5, 7] [1] 2 0)
            (.big [0, 1, 5, 7] [1, 2, 0, 3] 1 0)
            (.branch
              (.big [0, 5, 6, 7] [1, 2] 3 0)
              (.big [0, 1, 5, 6, 7] [1, 2, 3, 0, 4] 1 0)
              (.big [0, 1, 3, 5, 6, 7] [1, 0, 3, 5, 2, 4, 0, 1] 3 0)
              (.big [0, 1, 5, 6, 7] [1, 2, 4, 0, 3] 1 0)
              (.big [0, 5, 6, 7] [1, 3] 2 0))
            (.big [0, 1, 5, 7] [1, 3, 0, 2] 1 0)
            (.big [0, 5, 7] [2] 1 0))
          (.big [0, 1, 3, 4, 7] [1, 2, 4, 0, 3] 1 0)
          (.big [0, 3, 4, 7] [1, 3] 2 0))
        (.big [0, 1, 3, 7] [1, 3, 0, 2] 1 0)
        (.big [0, 3, 7] [2] 1 0))
      (.branch
        (.big [0, 3, 7] [1] 2 0)
        (.big [0, 1, 2, 3, 7] [1, 3, 4] 2 0)
        (.big [0, 1, 2, 3, 7] [1, 3, 4, 0, 2] 3 0)
        (.big [0, 1, 2, 3, 7] [1, 0, 2, 3] 4 0)
        (.big [0, 3, 7] [2] 1 0))
      (.big [0, 1, 2, 7] [1, 3] 2 0))
    (.branch
      (.big [0, 1, 2, 7] [0, 3, 1] 2 0)
      (.branch
        (.big [0, 3, 7] [1] 2 0)
        (.big [0, 1, 3, 7] [2, 3] 1 0)
        (.big [0, 1, 3, 7] [2, 3, 0, 1] 2 0)
        (.big [0, 1, 3, 7] [0, 1, 2] 3 0)
        (.big [0, 3, 7] [2] 1 0))
      (.big [0, 1, 2, 7] [3, 1, 0] 2 1)
      (.big [0, 1, 2, 7] [1, 3] 2 0)
      (.big [1, 2, 7] [0] 2 1))
    (.big [0, 1, 7] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[-1]` is correct. -/
theorem check_extTreeSevenAffinePart1 :
    extTreeSevenAffinePart1.check (repRows .affineE₆)
      (ExceptionalType.rank .affineE₆) [.affineE₇, .ellipticE₆] [-1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, -1]`. -/
def extTreeSevenAffinePart2 : ExtTree :=
  .branch
    (.big [1, 2, 7] [1] 2 0)
    (.big [0, 1, 2, 7] [2, 1, 3] 1 0)
    (.branch
      (.big [0, 1, 3, 7] [1, 2] 3 0)
      (.big [0, 1, 2, 3, 7] [1, 2, 3, 0, 4] 2 0)
      (.branch
        (.big [3, 4, 7] [1, 2] 1 0)
        (.branch
          (.big [0, 1, 5, 7] [1, 2] 3 0)
          (.big [0, 1, 3, 4, 5, 7] [1, 2, 3, 4] 5 0)
          (.branch
            (.big [5, 6, 7] [1, 2] 1 0)
            (.big [0, 1, 3, 4, 5, 6, 7] [1, 2, 3, 4, 5] 6 0)
            (.big [0, 1, 3, 4, 5, 7] [1, 2, 4, 3, 0, 5] 4 0)
            (.big [0, 1, 3, 4, 5, 6, 7] [1, 2, 3, 4, 6] 5 0)
            (.big [4, 6, 7] [2, 1] 2 0))
          (.big [0, 1, 3, 4, 5, 7] [1, 2, 3, 5] 4 0)
          (.big [0, 1, 5, 7] [1, 3] 2 0))
        (.branch
          (.big [0, 1, 5, 7] [1, 2] 3 0)
          (.big [0, 1, 2, 5, 7] [1, 2, 3, 0, 4] 2 0)
          (.branch
            (.big [5, 6, 7] [1, 2] 1 0)
            (.big [0, 1, 3, 5, 6, 7] [1, 4, 2, 3, 0, 5] 2 0)
            (.big [0, 1, 2, 3, 4, 5, 6, 7] [1, 3, 0, 7, 5, 0, 6, 4, 2, 3] 5 0)
            (.big [0, 1, 3, 5, 6, 7] [1, 3, 5, 4, 0, 4] 2 0)
            (.big [1, 6, 7] [2, 1] 2 0))
          (.big [0, 1, 2, 5, 7] [1, 2, 4, 0, 3] 2 0)
          (.big [0, 1, 5, 7] [1, 3] 2 0))
        (.branch
          (.big [0, 1, 5, 7] [1, 2] 3 0)
          (.big [0, 1, 3, 4, 5, 7] [1, 2, 4, 5] 3 0)
          (.branch
            (.big [5, 6, 7] [1, 2] 1 0)
            (.big [0, 1, 3, 4, 5, 6, 7] [1, 2, 4, 5, 6] 3 0)
            (.big [0, 1, 3, 4, 5, 7] [5, 1, 4, 2, 0, 3] 4 0)
            (.big [0, 1, 2, 3, 4, 7] [1, 5, 3, 2, 0, 4] 2 0)
            (.big [1, 6, 7] [2, 1] 2 0))
          (.big [0, 1, 2, 5, 7] [1, 2, 4, 0, 3] 2 0)
          (.big [0, 1, 5, 7] [1, 3] 2 0))
        (.big [1, 4, 7] [2, 1] 2 0))
      (.big [0, 1, 2, 3, 7] [1, 2, 4, 0, 3] 2 0)
      (.big [0, 1, 3, 7] [1, 3] 2 0))
    (.big [0, 1, 2, 7] [3, 1, 2] 1 0)
    (.big [1, 2, 7] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, -1]` is correct. -/
theorem check_extTreeSevenAffinePart2 :
    extTreeSevenAffinePart2.check (repRows .affineE₆)
      (ExceptionalType.rank .affineE₆) [.affineE₇, .ellipticE₆] [0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, -1]`. -/
def extTreeSevenAffinePart3 : ExtTree :=
  .branch
    (.big [0, 3, 7] [1, 2] 1 0)
    (.branch
      (.big [3, 4, 7] [1] 2 0)
      (.big [0, 3, 4, 7] [2, 1, 3] 1 0)
      (.branch
        (.big [0, 3, 5, 7] [1, 2] 3 0)
        (.big [0, 1, 2, 3, 5, 7] [1, 2, 3, 4] 5 0)
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 5, 6, 7] [1, 2, 3, 4, 5] 6 0)
          (.big [0, 1, 2, 3, 5, 7] [3, 1, 4, 2, 0, 5] 4 0)
          (.big [0, 1, 2, 3, 5, 6, 7] [1, 2, 3, 4, 6] 5 0)
          (.big [3, 6, 7] [2, 1] 2 0))
        (.big [0, 1, 2, 3, 5, 7] [1, 2, 3, 5] 4 0)
        (.big [0, 3, 5, 7] [1, 3] 2 0))
      (.big [0, 3, 4, 7] [3, 1, 2] 1 0)
      (.big [3, 4, 7] [2] 1 0))
    (.branch
      (.big [3, 4, 7] [1, 2] 1 0)
      (.branch
        (.big [0, 5, 7] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 7] [1, 2, 3, 4, 5] 6 0)
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7] [6, 1, 5, 3, 4, 0, 7] 2 0)
          (.big [0, 1, 2, 3, 4, 5, 7] [5, 2, 3, 1, 4, 0, 6] 5 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7] [7, 1, 4, 2, 3, 6, 0] 6 5)
          (.big [4, 6, 7] [2, 1] 2 0))
        (.big [0, 1, 2, 3, 4, 5, 7] [1, 2, 3, 4, 6] 5 0)
        (.big [4, 5, 7] [2, 1] 2 0))
      (.branch
        (.big [0, 5, 7] [1, 2] 1 0)
        (.branch
          (.big [5, 6, 7] [1] 2 0)
          (.big [0, 5, 6, 7] [2, 1, 3] 1 0)
          (.big [0, 1, 2, 3, 5, 7] [4, 1, 3, 2, 0, 5] 3 0)
          (.big [0, 5, 6, 7] [3, 1, 2] 1 0)
          (.big [5, 6, 7] [2] 1 0))
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 5, 6, 7] [1, 4, 5, 0, 3, 6, 2, 0] 5 2)
          (.big [0, 1, 2, 3, 4, 5, 6, 7] [5, 3, 5, 1, 0, 2, 5, 3, 7, 6, 1, 0, 3, 4, 1] 5 4)
          (.big [0, 1, 2, 3, 5, 6, 7] [4, 1, 0, 6, 5, 3, 2, 0] 4 2)
          (.big [2, 6, 7] [2, 1] 2 0))
        (.branch
          (.big [2, 6, 7] [0, 2, 1] 2 0)
          (.big [0, 1, 2, 3, 5, 7] [1, 2, 5, 3, 0, 4] 3 0)
          (.big [0, 1, 2, 5, 6, 7] [1, 2, 5, 3, 0] 4 3)
          (.big [2, 5, 6, 7] [1, 3, 2] 3 0)
          (.big [5, 6, 7] [0] 2 1))
        (.big [2, 5, 7] [2, 1] 2 0))
      (.branch
        (.big [0, 5, 7] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 7] [1, 2, 3, 5, 6] 4 0)
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7] [7, 5, 1, 6, 2, 0, 4] 3 0)
          (.big [0, 1, 2, 3, 4, 5, 7] [5, 3, 6, 0, 2, 4, 1, 0] 5 1)
          (.big [0, 1, 2, 3, 4, 5, 6, 7] [7, 4, 6, 5, 1, 2, 3] 7 0)
          (.big [2, 6, 7] [2, 1] 2 0))
        (.branch
          (.big [4, 6, 7] [2, 1] 2 0)
          (.big [0, 1, 2, 3, 4, 5, 7] [6, 1, 3, 0, 5, 4] 2 0)
          (.big [0, 1, 2, 5, 6, 7] [1, 2, 5, 3, 0] 4 3)
          (.big [2, 5, 6, 7] [1, 3, 2] 3 0)
          (.big [5, 6, 7] [0] 2 1))
        (.big [2, 5, 7] [2, 1] 2 0))
      (.big [2, 4, 7] [2, 1] 2 0))
    (.branch
      (.big [2, 4, 7] [0, 2, 1] 2 0)
      (.branch
        (.big [0, 5, 7] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 5, 7] [1, 2, 4, 5] 3 0)
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 5, 6, 7] [1, 2, 4, 5, 6] 3 0)
          (.big [0, 1, 2, 3, 5, 7] [2, 4, 1, 5, 0, 3] 4 0)
          (.big [0, 1, 2, 3, 5, 6, 7] [6, 1, 4, 0, 3, 5] 2 0)
          (.big [4, 6, 7] [2, 1] 2 0))
        (.big [0, 1, 2, 3, 5, 7] [0, 2, 3, 4, 5] 1 0)
        (.big [4, 5, 7] [2, 1] 2 0))
      (.big [0, 1, 2, 3, 4, 7] [1, 2, 5, 3, 0] 4 3)
      (.big [2, 3, 4, 7] [1, 3, 2] 3 0)
      (.big [3, 4, 7] [0] 2 1))
    (.big [2, 3, 7] [2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, -1]` is correct. -/
theorem check_extTreeSevenAffinePart3 :
    extTreeSevenAffinePart3.check (repRows .affineE₆)
      (ExceptionalType.rank .affineE₆) [.affineE₇, .ellipticE₆] [0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, -1]`. -/
def extTreeSevenAffinePart4 : ExtTree :=
  .branch
    (.big [3, 4, 7] [1] 2 0)
    (.big [0, 3, 4, 7] [2, 1, 3] 1 0)
    (.branch
      (.big [0, 3, 5, 7] [1, 2] 3 0)
      (.big [0, 1, 3, 5, 7] [1, 2, 3, 0, 4] 1 0)
      (.branch
        (.big [5, 6, 7] [1, 2] 1 0)
        (.big [0, 3, 4, 5, 6, 7] [1, 3, 4, 5, 0, 5] 2 0)
        (.big [0, 1, 3, 4, 5, 6, 7] [2, 4, 0, 3, 1, 0, 4, 6, 0, 6] 5 0)
        (.big [0, 1, 3, 5, 6, 7] [2, 1, 3, 5, 0, 4] 1 0)
        (.big [3, 6, 7] [2, 1] 2 0))
      (.big [0, 1, 3, 5, 7] [1, 2, 4, 0, 3] 1 0)
      (.big [0, 3, 5, 7] [1, 3] 2 0))
    (.big [0, 3, 4, 7] [3, 1, 2] 1 0)
    (.big [3, 4, 7] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, -1]` is correct. -/
theorem check_extTreeSevenAffinePart4 :
    extTreeSevenAffinePart4.check (repRows .affineE₆)
      (ExceptionalType.rank .affineE₆) [.affineE₇, .ellipticE₆] [0, 0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0]`. -/
def extTreeSevenAffinePart5 : ExtTree :=
  .branch
    (.big [3, 4, 7] [1, 2] 1 0)
    (.branch
      (.big [0, 5, 7] [1, 2] 1 0)
      (.branch
        (.big [5, 6, 7] [1] 2 0)
        (.big [0, 5, 6, 7] [2, 1, 3] 1 0)
        (.big [0, 1, 3, 4, 5, 7] [4, 1, 0, 3, 2, 0, 5] 2 1)
        (.big [0, 5, 6, 7] [3, 1, 2] 1 0)
        (.big [5, 6, 7] [2] 1 0))
      (.branch
        (.big [5, 6, 7] [1, 2] 1 0)
        (.big [0, 1, 3, 4, 5, 6, 7] [1, 3, 2, 0, 5, 4, 6, 1] 6 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7] [4, 1, 5, 0, 2, 3, 6, 5, 4, 1, 0, 7, 3] 5 0)
        (.big [0, 1, 3, 4, 5, 6, 7] [6, 2, 3, 1, 4, 0, 5] 1 0)
        (.big [4, 6, 7] [2, 1] 2 0))
      (.branch
        (.big [4, 6, 7] [0, 2, 1] 2 0)
        (.big [0, 1, 3, 4, 5, 7] [5, 2, 3, 1, 0, 4] 1 0)
        (.big [0, 3, 4, 5, 6, 7] [1, 2, 5, 3, 0] 4 3)
        (.big [4, 5, 6, 7] [1, 3, 2] 3 0)
        (.big [5, 6, 7] [0] 2 1))
      (.big [4, 5, 7] [2, 1] 2 0))
    (.branch
      (.big [0, 5, 7] [1, 2] 1 0)
      (.branch
        (.big [5, 6, 7] [1] 2 0)
        (.big [0, 5, 6, 7] [2, 1, 3] 1 0)
        (.big [0, 1, 2, 3, 5, 6, 7] [1, 4, 0, 6, 2, 3, 5, 0, 1] 2 0)
        (.big [0, 5, 6, 7] [3, 1, 2] 1 0)
        (.big [5, 6, 7] [2] 1 0))
      (.branch
        (.big [5, 6, 7] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7] [3, 1, 0, 6, 5, 4, 2, 1, 3, 6, 0, 7, 5] 3 0)
        (.zero)
        (.big [0, 1, 2, 3, 4, 5, 6, 7] [5, 1, 0, 6, 3, 2, 0, 4, 7, 1, 5, 3, 2, 0] 7 3)
        (.big [5, 6, 7] [0, 1, 2] 1 0))
      (.branch
        (.big [0, 1, 3, 4, 5, 6, 7] [2, 0, 4, 1, 3, 6, 0, 2, 5, 0] 5 3)
        (.big [0, 1, 2, 3, 4, 5, 6, 7] [3, 1, 0, 4, 5, 2, 1, 7, 3, 0, 6, 5] 3 0)
        (.big [0, 1, 2, 3, 5, 6, 7] [4, 0, 5, 1, 3, 6, 2, 4, 0] 4 2)
        (.big [0, 5, 6, 7] [1, 0, 2, 3] 2 0)
        (.big [5, 6, 7] [0] 2 1))
      (.big [0, 5, 7] [0, 1, 2] 1 0))
    (.branch
      (.big [0, 5, 7] [1, 2] 1 0)
      (.branch
        (.big [5, 6, 7] [1] 2 0)
        (.big [0, 5, 6, 7] [2, 1, 3] 1 0)
        (.big [0, 3, 4, 5, 6, 7] [3, 1, 5, 2, 0, 2] 4 0)
        (.big [0, 5, 6, 7] [3, 1, 2] 1 0)
        (.big [5, 6, 7] [2] 1 0))
      (.branch
        (.big [5, 6, 7] [1, 2] 1 0)
        (.big [0, 1, 3, 4, 5, 6, 7] [2, 6, 1, 4, 0, 3, 5, 0] 5 1)
        (.big [0, 1, 2, 3, 4, 5, 6, 7] [3, 5, 0, 1, 4, 6, 0, 7, 0, 3, 2, 5, 0, 7] 3 2)
        (.big [0, 1, 3, 4, 5, 6, 7] [2, 4, 0, 1, 5, 3, 0, 6] 1 0)
        (.big [4, 6, 7] [0, 2, 1] 2 0))
      (.branch
        (.big [4, 6, 7] [2, 1] 2 0)
        (.big [0, 1, 3, 4, 5, 7] [2, 0, 3, 1, 4, 0, 5] 1 0)
        (.big [0, 1, 3, 4, 5, 7] [4, 2, 0, 5, 1, 3, 4] 3 0)
        (.big [4, 5, 6, 7] [0, 1, 3, 2] 3 0)
        (.big [5, 6, 7] [0] 2 1))
      (.big [0, 5, 7] [0, 1, 2] 1 0))
    (.big [3, 4, 7] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0]` is correct. -/
theorem check_extTreeSevenAffinePart5 :
    extTreeSevenAffinePart5.check (repRows .affineE₆)
      (ExceptionalType.rank .affineE₆) [.affineE₇, .ellipticE₆] [0, 0, 0, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1]`. -/
def extTreeSevenAffinePart6 : ExtTree :=
  .branch
    (.branch
      (.big [4, 5, 7] [0, 2] 1 0)
      (.big [4, 5, 7] [0, 2, 0] 2 1)
      (.branch
        (.big [4, 6, 7] [0, 2] 1 0)
        (.big [4, 6, 7] [0, 2, 0] 2 1)
        (.big [0, 1, 3, 4, 5, 6, 7] [1, 0, 2, 4, 3, 6, 0, 1, 0] 5 1)
        (.big [4, 6, 7] [2, 0] 2 1)
        (.big [4, 6, 7] [2] 1 0))
      (.big [4, 5, 7] [2, 0] 2 1)
      (.big [4, 5, 7] [2] 1 0))
    (.branch
      (.big [0, 5, 7] [1, 2] 1 0)
      (.big [0, 1, 3, 5, 7] [1, 3, 4, 0, 2] 1 0)
      (.branch
        (.big [5, 6, 7] [1, 2] 1 0)
        (.big [0, 1, 3, 5, 6, 7] [5, 1, 3, 4, 0, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7] [5, 1, 0, 3, 6, 2, 1, 4, 0, 5, 7, 1] 5 3)
        (.big [0, 1, 3, 5, 6, 7] [3, 2, 0, 5, 1, 4, 2] 4 0)
        (.big [4, 6, 7] [2, 1] 2 0))
      (.branch
        (.big [3, 6, 7] [2, 1] 2 0)
        (.big [0, 1, 3, 5, 7] [2, 4, 0, 1, 3, 2] 3 0)
        (.big [0, 3, 5, 6, 7] [1, 0, 4, 2, 1] 3 2)
        (.big [4, 5, 6, 7] [1, 3, 2] 3 0)
        (.big [5, 6, 7] [0] 2 1))
      (.big [4, 5, 7] [2, 1] 2 0))
    (.branch
      (.big [0, 5, 7] [1, 2] 1 0)
      (.big [0, 3, 4, 5, 7] [3, 4, 1, 0] 2 1)
      (.branch
        (.big [5, 6, 7] [1, 2] 1 0)
        (.big [0, 3, 4, 5, 6, 7] [1, 4, 3, 0, 5, 1] 5 2)
        (.big [0, 1, 3, 4, 5, 6, 7] [2, 4, 0, 6, 1, 4, 2, 3, 1, 3] 5 1)
        (.big [0, 3, 4, 5, 6, 7] [1, 3, 0, 5, 4, 1, 4] 2 1)
        (.big [3, 6, 7] [0, 2, 1] 2 0))
      (.branch
        (.big [3, 6, 7] [2, 1] 2 0)
        (.big [0, 3, 4, 5, 7] [1, 4, 0, 3, 1, 3] 2 1)
        (.big [0, 3, 5, 6, 7] [1, 0, 4, 2, 1] 3 2)
        (.big [0, 3, 5, 6, 7] [1, 0, 2, 4] 3 1)
        (.big [5, 6, 7] [0] 2 1))
      (.big [0, 3, 5, 7] [0, 1, 2] 3 0))
    (.big [0, 3, 4, 7] [1, 0, 2, 3] 2 0)
    (.big [3, 4, 7] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1]` is correct. -/
theorem check_extTreeSevenAffinePart6 :
    extTreeSevenAffinePart6.check (repRows .affineE₆)
      (ExceptionalType.rank .affineE₆) [.affineE₇, .ellipticE₆] [0, 0, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0]`. -/
def extTreeSevenAffinePart7 : ExtTree :=
  .branch
    (.big [0, 3, 7] [1, 2] 1 0)
    extTreeSevenAffinePart4
    extTreeSevenAffinePart5
    extTreeSevenAffinePart6
    (.big [0, 3, 7] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0]` is correct. -/
theorem check_extTreeSevenAffinePart7 :
    extTreeSevenAffinePart7.check (repRows .affineE₆)
      (ExceptionalType.rank .affineE₆) [.affineE₇, .ellipticE₆] [0, 0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeSevenAffinePart4
    check_extTreeSevenAffinePart5
    check_extTreeSevenAffinePart6
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1]`. -/
def extTreeSevenAffinePart8 : ExtTree :=
  .branch
    (.big [0, 3, 7] [1, 2] 1 0)
    (.branch
      (.big [3, 4, 7] [1] 2 0)
      (.big [0, 3, 4, 7] [2, 1, 3] 1 0)
      (.branch
        (.big [0, 3, 5, 7] [1, 2] 3 0)
        (.big [0, 1, 2, 3, 5, 7] [1, 3, 4, 5] 2 0)
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 5, 6, 7] [1, 3, 4, 5, 6] 2 0)
          (.big [0, 1, 2, 3, 5, 7] [3, 4, 5, 1, 0, 2] 4 0)
          (.big [0, 1, 2, 3, 6, 7] [5, 3, 1, 4, 0, 2] 4 0)
          (.big [3, 6, 7] [2, 1] 2 0))
        (.big [0, 1, 2, 3, 5, 7] [1, 0, 2, 4, 5] 3 0)
        (.big [0, 3, 5, 7] [1, 3] 2 0))
      (.big [0, 3, 4, 7] [3, 1, 2] 1 0)
      (.big [3, 4, 7] [2] 1 0))
    (.branch
      (.big [3, 4, 7] [1, 2] 1 0)
      (.branch
        (.big [0, 5, 7] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 7] [1, 3, 4, 5, 6] 2 0)
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7] [7, 5, 4, 6, 1, 3] 2 0)
          (.big [0, 1, 2, 3, 4, 5, 7] [6, 3, 1, 4, 5, 0, 2] 5 0)
          (.big [0, 1, 2, 3, 4, 6, 7] [6, 3, 1, 4, 5, 0, 2] 5 0)
          (.big [4, 6, 7] [2, 1] 2 0))
        (.branch
          (.big [2, 6, 7] [2, 1] 2 0)
          (.big [0, 1, 2, 3, 4, 5, 7] [6, 3, 1, 2, 4, 0] 5 2)
          (.big [0, 3, 4, 5, 6, 7] [1, 2, 5, 3, 0] 4 3)
          (.big [4, 5, 6, 7] [1, 3, 2] 3 0)
          (.big [5, 6, 7] [0] 2 1))
        (.big [4, 5, 7] [2, 1] 2 0))
      (.branch
        (.big [0, 5, 7] [1, 2] 1 0)
        (.branch
          (.big [5, 6, 7] [1] 2 0)
          (.big [0, 5, 6, 7] [2, 1, 3] 1 0)
          (.big [0, 1, 2, 5, 6, 7] [5, 3, 1, 4, 0, 2] 4 0)
          (.big [0, 5, 6, 7] [3, 1, 2] 1 0)
          (.big [5, 6, 7] [2] 1 0))
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 5, 6, 7] [5, 3, 1, 4, 6, 0, 2] 3 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7] [5, 3, 7, 0, 2, 1, 6, 4, 2, 5, 3, 0, 6, 7, 1] 5 0)
          (.big [0, 1, 2, 3, 5, 6, 7] [4, 1, 0, 3, 5, 2, 0, 6] 3 0)
          (.big [2, 6, 7] [0, 2, 1] 2 0))
        (.branch
          (.big [2, 6, 7] [2, 1] 2 0)
          (.big [0, 1, 2, 3, 5, 7] [1, 0, 4, 3, 2, 0, 5] 3 0)
          (.big [0, 1, 2, 5, 6, 7] [3, 1, 0, 5, 2, 3, 2] 4 3)
          (.big [2, 5, 6, 7] [0, 1, 3, 2] 3 0)
          (.big [5, 6, 7] [0] 2 1))
        (.big [0, 5, 7] [0, 1, 2] 1 0))
      (.branch
        (.big [0, 5, 7] [1, 2] 1 0)
        (.branch
          (.big [5, 6, 7] [1] 2 0)
          (.big [0, 5, 6, 7] [2, 1, 3] 1 0)
          (.big [0, 3, 4, 5, 6, 7] [3, 1, 4, 5, 0, 2] 4 0)
          (.big [0, 5, 6, 7] [3, 1, 2] 1 0)
          (.big [5, 6, 7] [2] 1 0))
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7] [1, 7, 4, 6, 5, 3, 2] 7 0)
          (.big [0, 1, 2, 3, 4, 5, 7] [3, 1, 0, 2, 5, 4, 0, 6] 5 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7] [3, 1, 5, 0, 2, 4, 6] 7 0)
          (.big [2, 6, 7] [0, 2, 1] 2 0))
        (.branch
          (.big [4, 6, 7] [2, 1] 2 0)
          (.big [0, 1, 2, 3, 4, 5, 7] [6, 3, 2, 4, 5, 1] 6 0)
          (.big [0, 1, 2, 5, 6, 7] [1, 3, 0, 5, 2, 3, 2] 4 3)
          (.big [2, 5, 6, 7] [0, 1, 3, 2] 3 0)
          (.big [5, 6, 7] [0] 2 1))
        (.big [0, 5, 7] [0, 1, 2] 1 0))
      (.big [2, 4, 7] [0, 2, 1] 2 0))
    (.branch
      (.big [2, 4, 7] [2, 1] 2 0)
      (.branch
        (.big [0, 5, 7] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 5, 7] [1, 0, 2, 3, 5] 4 0)
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 5, 6, 7] [6, 4, 1, 0, 2, 3] 5 0)
          (.big [0, 1, 2, 3, 5, 7] [1, 3, 0, 5, 4, 3, 2] 4 3)
          (.big [0, 1, 2, 3, 5, 6, 7] [4, 6, 2, 5, 3, 1] 6 0)
          (.big [4, 6, 7] [2, 1] 2 0))
        (.big [0, 1, 2, 3, 5, 7] [1, 0, 2, 3, 4] 5 0)
        (.big [4, 5, 7] [2, 1] 2 0))
      (.branch
        (.big [0, 5, 7] [1, 2] 1 0)
        (.big [0, 3, 4, 5, 7] [3, 4, 1, 0] 2 1)
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 5, 6, 7] [6, 1, 5, 3, 4, 0] 3 2)
          (.big [0, 1, 2, 3, 5, 7] [3, 1, 0, 5, 4, 3, 2] 4 3)
          (.big [0, 2, 3, 5, 6, 7] [2, 3, 0, 5, 1, 4, 2] 5 4)
          (.big [2, 6, 7] [0, 2, 1] 2 0))
        (.big [0, 1, 2, 3, 5, 7] [1, 0, 2, 3, 4] 5 0)
        (.big [0, 3, 5, 7] [0, 1, 2] 3 0))
      (.big [2, 3, 4, 7] [0, 1, 3, 2] 3 0)
      (.big [3, 4, 7] [0] 2 1))
    (.big [0, 3, 7] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1]` is correct. -/
theorem check_extTreeSevenAffinePart8 :
    extTreeSevenAffinePart8.check (repRows .affineE₆)
      (ExceptionalType.rank .affineE₆) [.affineE₇, .ellipticE₆] [0, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0]`. -/
def extTreeSevenAffinePart9 : ExtTree :=
  .branch
    (.big [1, 2, 7] [1, 2] 1 0)
    extTreeSevenAffinePart3
    extTreeSevenAffinePart7
    extTreeSevenAffinePart8
    (.big [1, 2, 7] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0]` is correct. -/
theorem check_extTreeSevenAffinePart9 :
    extTreeSevenAffinePart9.check (repRows .affineE₆)
      (ExceptionalType.rank .affineE₆) [.affineE₇, .ellipticE₆] [0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeSevenAffinePart3
    check_extTreeSevenAffinePart7
    check_extTreeSevenAffinePart8
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 1, -2]`. -/
def extTreeSevenAffinePart10 : ExtTree :=
  .branch
    (.big [2, 3, 7] [0, 2] 1 0)
    (.big [2, 3, 7] [0, 2, 0] 2 1)
    (.branch
      (.big [2, 4, 7] [0, 2] 1 0)
      (.big [2, 4, 7] [0, 2, 0] 2 1)
      (.branch
        (.big [2, 5, 7] [0, 2] 1 0)
        (.big [2, 5, 7] [0, 2, 0] 2 1)
        (.branch
          (.big [2, 6, 7] [0, 2] 1 0)
          (.big [2, 6, 7] [0, 2, 0] 2 1)
          (.big [0, 1, 2, 3, 5, 6, 7] [3, 0, 1, 4, 5, 0, 2, 6, 3, 4] 3 0)
          (.big [2, 6, 7] [2, 0] 2 1)
          (.big [2, 6, 7] [2] 1 0))
        (.big [2, 5, 7] [2, 0] 2 1)
        (.big [2, 5, 7] [2] 1 0))
      (.big [2, 4, 7] [2, 0] 2 1)
      (.big [2, 4, 7] [2] 1 0))
    (.big [2, 3, 7] [2, 0] 2 1)
    (.big [2, 3, 7] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 1, -2]` is correct. -/
theorem check_extTreeSevenAffinePart10 :
    extTreeSevenAffinePart10.check (repRows .affineE₆)
      (ExceptionalType.rank .affineE₆) [.affineE₇, .ellipticE₆] [0, 1, -2] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 1, -1]`. -/
def extTreeSevenAffinePart11 : ExtTree :=
  .branch
    (.big [0, 3, 7] [1, 2] 1 0)
    (.branch
      (.big [3, 4, 7] [1] 2 0)
      (.big [0, 1, 3, 4, 7] [2, 3, 4] 1 0)
      (.big [0, 1, 3, 4, 7] [2, 3, 4, 0, 1] 3 0)
      (.big [0, 3, 4, 7] [3, 1, 2] 1 0)
      (.big [3, 4, 7] [2] 1 0))
    (.branch
      (.big [3, 4, 7] [1, 2] 1 0)
      (.branch
        (.big [0, 5, 7] [1, 2] 1 0)
        (.big [0, 1, 3, 4, 5, 7] [2, 3, 4, 5] 1 0)
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.big [0, 1, 3, 4, 5, 6, 7] [2, 3, 4, 5, 6] 1 0)
          (.big [0, 1, 3, 4, 5, 7] [3, 4, 0, 5, 1, 2, 0] 4 2)
          (.big [0, 1, 3, 4, 5, 6, 7] [6, 4, 1, 3, 0, 2] 5 1)
          (.big [4, 6, 7] [2, 1] 2 0))
        (.big [0, 1, 3, 4, 5, 7] [0, 1, 3, 4, 5] 2 0)
        (.big [4, 5, 7] [2, 1] 2 0))
      (.branch
        (.big [0, 5, 7] [1, 2] 1 0)
        (.branch
          (.big [5, 6, 7] [1] 2 0)
          (.big [0, 1, 5, 6, 7] [2, 3, 4] 1 0)
          (.big [0, 1, 3, 5, 7] [2, 3, 4, 0, 1] 2 0)
          (.big [0, 5, 6, 7] [3, 1, 2] 1 0)
          (.big [5, 6, 7] [2] 1 0))
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.big [0, 1, 3, 5, 6, 7] [3, 5, 4, 1, 0, 1] 2 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7] [3, 5, 0, 3, 1, 3, 5, 7, 6, 2, 4, 3, 0] 3 2)
          (.big [0, 1, 3, 5, 6, 7] [3, 0, 4, 1, 2, 0, 5] 2 0)
          (.big [2, 6, 7] [2, 1] 2 0))
        (.branch
          (.big [1, 6, 7] [2, 1] 2 0)
          (.big [0, 1, 3, 5, 7] [3, 4, 0, 2, 1, 3] 1 0)
          (.big [0, 1, 5, 6, 7] [1, 0, 4, 2, 1] 3 2)
          (.big [2, 5, 6, 7] [1, 3, 2] 3 0)
          (.big [5, 6, 7] [0] 2 1))
        (.big [2, 5, 7] [2, 1] 2 0))
      (.branch
        (.big [0, 5, 7] [1, 2] 1 0)
        (.big [0, 1, 3, 4, 5, 7] [1, 0, 2, 4, 5] 3 1)
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.big [0, 1, 4, 5, 6, 7] [5, 3, 1, 0, 4, 1] 4 2)
          (.big [0, 1, 3, 4, 5, 7] [2, 0, 3, 1, 4, 0, 5] 4 0)
          (.big [0, 1, 3, 4, 5, 6, 7] [1, 2, 0, 6, 4, 3, 1] 5 3)
          (.big [2, 6, 7] [2, 1] 2 0))
        (.branch
          (.big [4, 6, 7] [2, 1] 2 0)
          (.big [0, 1, 3, 4, 5, 7] [2, 0, 1, 3, 4] 5 0)
          (.big [0, 1, 5, 6, 7] [1, 0, 4, 2, 1] 3 2)
          (.big [2, 5, 6, 7] [1, 3, 2] 3 0)
          (.big [5, 6, 7] [0] 2 1))
        (.big [2, 5, 7] [2, 1] 2 0))
      (.big [2, 4, 7] [2, 1] 2 0))
    (.branch
      (.big [1, 4, 7] [2, 1] 2 0)
      (.branch
        (.big [0, 5, 7] [1, 2] 1 0)
        (.big [0, 1, 3, 5, 7] [0, 1, 2, 4] 3 0)
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.big [0, 1, 3, 5, 6, 7] [0, 1, 2, 4, 5] 3 0)
          (.big [0, 1, 3, 5, 7] [2, 0, 4, 1, 2, 3] 1 0)
          (.big [0, 1, 3, 5, 6, 7] [5, 3, 4, 1, 2] 5 0)
          (.big [4, 6, 7] [2, 1] 2 0))
        (.big [0, 1, 3, 5, 7] [0, 1, 2, 3] 4 0)
        (.big [4, 5, 7] [2, 1] 2 0))
      (.big [0, 1, 3, 4, 7] [1, 0, 4, 2, 1] 3 2)
      (.big [2, 3, 4, 7] [1, 3, 2] 3 0)
      (.big [3, 4, 7] [0] 2 1))
    (.big [2, 3, 7] [2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 1, -1]` is correct. -/
theorem check_extTreeSevenAffinePart11 :
    extTreeSevenAffinePart11.check (repRows .affineE₆)
      (ExceptionalType.rank .affineE₆) [.affineE₇, .ellipticE₆] [0, 1, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 1, 0]`. -/
def extTreeSevenAffinePart12 : ExtTree :=
  .branch
    (.big [0, 3, 7] [1, 2] 1 0)
    (.big [0, 1, 2, 3, 7] [3, 4, 1, 0] 2 1)
    (.branch
      (.big [3, 4, 7] [1, 2] 1 0)
      (.big [0, 1, 2, 3, 4, 7] [3, 4, 5, 1, 0] 2 1)
      (.branch
        (.big [0, 5, 7] [1, 2] 1 0)
        (.big [0, 1, 2, 5, 7] [3, 4, 1, 0] 2 1)
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.big [0, 1, 2, 5, 6, 7] [3, 4, 5, 1, 0] 2 1)
          (.big [0, 1, 2, 3, 4, 5, 7] [1, 3, 0, 6, 4, 5, 2, 1, 3, 0] 5 1)
          (.big [0, 1, 2, 3, 5, 6, 7] [1, 4, 0, 3, 6, 2, 5] 1 0)
          (.big [1, 6, 7] [0, 2, 1] 2 0))
        (.branch
          (.big [1, 6, 7] [2, 1] 2 0)
          (.big [0, 1, 3, 5, 7] [1, 0, 4, 3, 1, 3] 2 1)
          (.big [0, 1, 5, 6, 7] [1, 0, 4, 2, 1] 3 2)
          (.big [0, 1, 5, 6, 7] [1, 0, 2, 4] 3 1)
          (.big [5, 6, 7] [0] 2 1))
        (.big [0, 1, 5, 7] [0, 1, 2] 3 0))
      (.branch
        (.big [0, 5, 7] [1, 2] 1 0)
        (.big [0, 1, 2, 5, 7] [3, 4, 1, 0] 2 1)
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.big [0, 1, 3, 4, 5, 6, 7] [1, 2, 5, 6, 0, 4] 3 1)
          (.big [0, 1, 2, 3, 4, 5, 7] [1, 3, 0, 2, 5, 6, 4] 1 0)
          (.big [0, 1, 3, 4, 6, 7] [1, 2, 0, 5, 4, 3, 1] 5 3)
          (.big [1, 6, 7] [0, 2, 1] 2 0))
        (.branch
          (.big [4, 6, 7] [2, 1] 2 0)
          (.big [0, 1, 3, 4, 5, 7] [2, 0, 1, 3, 4] 5 0)
          (.big [0, 1, 5, 6, 7] [1, 0, 4, 2, 1] 3 2)
          (.big [0, 1, 5, 6, 7] [1, 0, 2, 4] 3 1)
          (.big [5, 6, 7] [0] 2 1))
        (.big [0, 1, 5, 7] [0, 1, 2] 3 0))
      (.big [1, 4, 7] [0, 2, 1] 2 0))
    (.big [0, 1, 2, 3, 7] [3, 0, 4, 1, 3] 2 1)
    (.big [0, 1, 3, 7] [0, 1, 2] 3 0)

/-- The part of the certificate for the new rows that begin with `[0, 1, 0]` is correct. -/
theorem check_extTreeSevenAffinePart12 :
    extTreeSevenAffinePart12.check (repRows .affineE₆)
      (ExceptionalType.rank .affineE₆) [.affineE₇, .ellipticE₆] [0, 1, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 1]`. -/
def extTreeSevenAffinePart13 : ExtTree :=
  .branch
    extTreeSevenAffinePart10
    extTreeSevenAffinePart11
    extTreeSevenAffinePart12
    (.big [0, 1, 2, 7] [1, 0, 2, 3] 2 0)
    (.big [1, 2, 7] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 1]` is correct. -/
theorem check_extTreeSevenAffinePart13 :
    extTreeSevenAffinePart13.check (repRows .affineE₆)
      (ExceptionalType.rank .affineE₆) [.affineE₇, .ellipticE₆] [0, 1] = true :=
  ExtTree.check_branch (by decide)
    check_extTreeSevenAffinePart10
    check_extTreeSevenAffinePart11
    check_extTreeSevenAffinePart12
    (by decide +kernel)
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0]`. -/
def extTreeSevenAffinePart14 : ExtTree :=
  .branch
    (.big [0, 1, 7] [1, 2] 1 0)
    extTreeSevenAffinePart2
    extTreeSevenAffinePart9
    extTreeSevenAffinePart13
    (.big [0, 1, 7] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0]` is correct. -/
theorem check_extTreeSevenAffinePart14 :
    extTreeSevenAffinePart14.check (repRows .affineE₆)
      (ExceptionalType.rank .affineE₆) [.affineE₇, .ellipticE₆] [0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeSevenAffinePart2
    check_extTreeSevenAffinePart9
    check_extTreeSevenAffinePart13
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1, -1, -1]`. -/
def extTreeSevenAffinePart15 : ExtTree :=
  .branch
    (.big [0, 1, 2, 3, 7] [1, 2, 3] 4 0)
    (.big [0, 1, 2, 3, 7] [2, 1, 3, 4] 1 0)
    (.branch
      (.big [3, 4, 7] [1, 2] 1 0)
      (.big [1, 2, 4, 7] [1, 0, 3, 0] 3 2)
      (.branch
        (.big [0, 1, 2, 5, 7] [1, 2, 3] 4 0)
        (.big [0, 1, 2, 5, 7] [2, 1, 3, 4] 1 0)
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.big [1, 2, 6, 7] [1, 0, 3, 0] 3 2)
          (.big [0, 1, 2, 3, 5, 6, 7] [3, 0, 2, 6, 1, 4, 3] 5 4)
          (.big [1, 2, 6, 7] [1, 3, 0] 3 2)
          (.big [0, 5, 6, 7] [0, 1] 3 2))
        (.big [0, 2, 5, 7] [0, 3, 2] 3 1)
        (.big [0, 5, 7] [0] 2 1))
      (.big [1, 2, 4, 7] [1, 3, 0] 3 2)
      (.big [0, 3, 4, 7] [0, 1] 3 2))
    (.big [0, 2, 3, 7] [0, 3, 2] 3 1)
    (.big [0, 3, 7] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, -1, -1]` is correct. -/
theorem check_extTreeSevenAffinePart15 :
    extTreeSevenAffinePart15.check (repRows .affineE₆)
      (ExceptionalType.rank .affineE₆) [.affineE₇, .ellipticE₆] [1, -1, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, -1, 0]`. -/
def extTreeSevenAffinePart16 : ExtTree :=
  .branch
    (.big [0, 1, 3, 7] [1, 2, 3] 2 0)
    (.branch
      (.big [3, 4, 7] [1] 2 0)
      (.big [0, 1, 3, 4, 7] [1, 3, 2, 4] 2 0)
      (.branch
        (.big [0, 1, 3, 5, 7] [1, 2, 3] 4 0)
        (.branch
          (.big [5, 6, 7] [1] 2 0)
          (.big [0, 1, 3, 5, 6, 7] [1, 2, 3, 4] 5 0)
          (.big [0, 1, 3, 4, 5, 7] [4, 1, 2, 3, 0, 5] 3 0)
          (.big [0, 1, 3, 5, 6, 7] [1, 2, 3, 5] 4 0)
          (.big [5, 6, 7] [2] 1 0))
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.big [0, 1, 3, 4, 5, 6, 7] [5, 1, 4, 2, 3, 0, 6] 3 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7] [5, 1, 3, 0, 4, 6, 7, 2, 1, 0, 5] 1 0)
          (.big [0, 1, 3, 4, 5, 6, 7] [4, 2, 6, 3, 1, 0, 5] 3 0)
          (.big [0, 5, 6, 7] [0, 1] 3 2))
        (.branch
          (.big [0, 5, 6, 7] [0, 3] 2 1)
          (.big [0, 1, 3, 4, 5, 7] [2, 5, 1, 4, 0, 4] 3 0)
          (.big [0, 5, 6, 7] [0, 1, 3] 2 1)
          (.big [0, 5, 6, 7] [0, 1] 3 2)
          (.big [5, 6, 7] [0] 2 1))
        (.big [0, 5, 7] [0] 2 1))
      (.big [0, 1, 3, 4, 7] [1, 4, 2, 3] 2 0)
      (.big [3, 4, 7] [2] 1 0))
    (.branch
      (.big [3, 4, 7] [1, 2] 1 0)
      (.branch
        (.big [0, 1, 5, 7] [1, 2, 3] 2 0)
        (.branch
          (.big [5, 6, 7] [1] 2 0)
          (.big [0, 1, 5, 6, 7] [1, 3, 2, 4] 2 0)
          (.big [0, 1, 2, 3, 4, 5, 7] [3, 1, 4, 5, 2, 0, 6] 2 0)
          (.big [0, 1, 5, 6, 7] [1, 4, 2, 3] 2 0)
          (.big [5, 6, 7] [2] 1 0))
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7] [4, 1, 7, 5, 2, 3, 0, 6, 7, 1] 3 0)
          (.next .affineE₇ [7, 4, 0, 5, 6] [4, 3, 0, 5, 6, 7, 1, 2])
          (.big [0, 4, 5, 6, 7] [0, 2, 4, 3] 4 1)
          (.big [0, 5, 6, 7] [0, 1] 3 2))
        (.big [0, 4, 5, 7] [0, 3, 2] 3 1)
        (.big [0, 5, 7] [0] 2 1))
      (.branch
        (.big [0, 1, 5, 7] [1, 2, 3] 2 0)
        (.branch
          (.big [5, 6, 7] [1] 2 0)
          (.big [0, 1, 5, 6, 7] [1, 3, 2, 4] 2 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7] [3, 5, 1, 0, 7, 2, 3, 4, 0, 6, 3] 6 1)
          (.big [0, 1, 5, 6, 7] [1, 4, 2, 3] 2 0)
          (.big [5, 6, 7] [2] 1 0))
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.next .affineE₇ [7, 6, 0, 3, 4] [6, 5, 0, 3, 4, 7, 1, 2])
          (.big [0, 1, 2, 3, 4, 5, 6, 7] [3, 0, 1, 5, 7, 6, 0, 3, 7, 0, 4, 7, 2] 4 3)
          (.big [0, 3, 5, 6, 7] [0, 1, 2, 4, 3] 4 1)
          (.big [0, 5, 6, 7] [0, 1] 3 2))
        (.big [0, 3, 5, 7] [0, 1, 2, 3] 2 0)
        (.big [0, 5, 7] [0] 2 1))
      (.branch
        (.big [4, 5, 7] [2, 1] 2 0)
        (.branch
          (.big [5, 6, 7] [1] 2 0)
          (.big [4, 5, 6, 7] [2, 3, 1] 3 0)
          (.big [0, 1, 3, 4, 5, 6, 7] [4, 5, 6, 1, 2, 0, 3] 5 0)
          (.big [0, 1, 5, 6, 7] [1, 4, 2, 3] 2 0)
          (.big [5, 6, 7] [2] 1 0))
        (.big [0, 3, 4, 5, 7] [0, 1, 2, 4, 2] 4 3)
        (.big [0, 3, 4, 5, 7] [0, 1, 2, 4] 3 2)
        (.big [0, 5, 7] [0] 2 1))
      (.big [0, 3, 4, 7] [0, 1] 3 2))
    (.branch
      (.big [0, 3, 4, 7] [0, 3] 2 1)
      (.branch
        (.big [0, 3, 5, 7] [3, 0] 2 1)
        (.branch
          (.big [5, 6, 7] [1] 2 0)
          (.big [0, 3, 6, 7] [0, 3, 1] 3 2)
          (.big [0, 1, 3, 5, 6, 7] [1, 3, 4, 5, 0, 2] 4 0)
          (.big [0, 3, 6, 7] [0, 1, 3, 1] 3 2)
          (.big [5, 6, 7] [2] 1 0))
        (.big [0, 3, 5, 7] [0, 1, 2, 3] 1 0)
        (.big [0, 3, 5, 7] [0, 1, 2] 3 0)
        (.big [0, 5, 7] [0] 2 1))
      (.big [0, 3, 4, 7] [0, 1, 3] 2 1)
      (.big [0, 3, 4, 7] [0, 1] 3 2)
      (.big [3, 4, 7] [0] 2 1))
    (.big [0, 3, 7] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, -1, 0]` is correct. -/
theorem check_extTreeSevenAffinePart16 :
    extTreeSevenAffinePart16.check (repRows .affineE₆)
      (ExceptionalType.rank .affineE₆) [.affineE₇, .ellipticE₆] [1, -1, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, -1, 1]`. -/
def extTreeSevenAffinePart17 : ExtTree :=
  .branch
    (.big [2, 3, 7] [2, 1] 2 0)
    (.big [1, 2, 3, 7] [0, 1, 3, 0] 3 2)
    (.branch
      (.big [3, 4, 7] [1, 2] 1 0)
      (.big [1, 2, 4, 7] [0, 1, 3, 0] 3 2)
      (.branch
        (.big [2, 5, 7] [2, 1] 2 0)
        (.big [1, 2, 5, 7] [0, 1, 3, 0] 3 2)
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.big [1, 2, 6, 7] [0, 1, 3, 0] 3 2)
          (.big [0, 1, 2, 3, 5, 6, 7] [3, 0, 4, 1, 6, 5, 2, 3, 6] 4 3)
          (.big [1, 2, 6, 7] [1, 0, 3, 1] 3 2)
          (.big [0, 5, 6, 7] [0, 1] 3 2))
        (.big [0, 2, 5, 7] [0, 1, 3, 2] 3 1)
        (.big [0, 5, 7] [0] 2 1))
      (.big [1, 2, 4, 7] [1, 0, 3, 1] 3 2)
      (.big [0, 3, 4, 7] [0, 1] 3 2))
    (.big [0, 2, 3, 7] [0, 1, 3, 2] 3 1)
    (.big [0, 3, 7] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, -1, 1]` is correct. -/
theorem check_extTreeSevenAffinePart17 :
    extTreeSevenAffinePart17.check (repRows .affineE₆)
      (ExceptionalType.rank .affineE₆) [.affineE₇, .ellipticE₆] [1, -1, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, -1]`. -/
def extTreeSevenAffinePart18 : ExtTree :=
  .branch
    (.big [1, 2, 7] [1] 2 0)
    extTreeSevenAffinePart15
    extTreeSevenAffinePart16
    extTreeSevenAffinePart17
    (.big [1, 2, 7] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[1, -1]` is correct. -/
theorem check_extTreeSevenAffinePart18 :
    extTreeSevenAffinePart18.check (repRows .affineE₆)
      (ExceptionalType.rank .affineE₆) [.affineE₇, .ellipticE₆] [1, -1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeSevenAffinePart15
    check_extTreeSevenAffinePart16
    check_extTreeSevenAffinePart17
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1, 0, -1]`. -/
def extTreeSevenAffinePart19 : ExtTree :=
  .branch
    (.big [2, 3, 7] [0, 2, 1] 2 0)
    (.branch
      (.big [3, 4, 7] [1] 2 0)
      (.big [2, 3, 4, 7] [0, 2, 3, 1] 3 0)
      (.branch
        (.big [2, 5, 7] [0, 2, 1] 2 0)
        (.branch
          (.big [5, 6, 7] [1] 2 0)
          (.big [2, 5, 6, 7] [0, 2, 3, 1] 3 0)
          (.big [0, 1, 2, 3, 5, 6, 7] [1, 3, 4, 2, 5, 0, 6] 5 0)
          (.big [0, 3, 5, 6, 7] [1, 4, 2, 3] 2 0)
          (.big [5, 6, 7] [2] 1 0))
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7] [1, 5, 2, 6, 3, 7, 0, 7] 4 0)
          (.next .affineE₇ [7, 2, 0, 5, 6] [2, 1, 0, 5, 6, 7, 3, 4])
          (.big [0, 2, 5, 6, 7] [0, 2, 4, 3] 4 1)
          (.big [0, 5, 6, 7] [0, 1] 3 2))
        (.big [0, 2, 5, 7] [0, 3, 2] 3 1)
        (.big [0, 5, 7] [0] 2 1))
      (.big [2, 3, 4, 7] [1, 2, 3, 1] 3 0)
      (.big [3, 4, 7] [2] 1 0))
    (.branch
      (.big [3, 4, 7] [1, 2] 1 0)
      (.branch
        (.big [2, 5, 7] [0, 2, 1] 2 0)
        (.branch
          (.big [5, 6, 7] [1] 2 0)
          (.big [2, 5, 6, 7] [0, 2, 3, 1] 3 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7] [4, 1, 6, 3, 5, 2, 6, 0, 7] 5 0)
          (.big [4, 5, 6, 7] [1, 2, 3, 1] 3 0)
          (.big [5, 6, 7] [2] 1 0))
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.next .ellipticE₆ [7, 2, 4, 6] [7, 0, 2, 1, 4, 3, 6, 5])
          (.big [0, 1, 3, 5, 6, 7] [0, 3, 2, 5, 0, 4, 1, 5] 2 1)
          (.big [0, 4, 5, 6, 7] [0, 2, 4, 3] 4 1)
          (.big [0, 5, 6, 7] [0, 1] 3 2))
        (.big [0, 4, 5, 7] [0, 3, 2] 3 1)
        (.big [0, 5, 7] [0] 2 1))
      (.branch
        (.big [2, 5, 7] [0, 2, 1] 2 0)
        (.branch
          (.big [5, 6, 7] [1] 2 0)
          (.big [2, 5, 6, 7] [0, 2, 3, 1] 3 0)
          (.next .affineE₇ [7, 2, 0, 3, 4] [2, 1, 0, 3, 4, 7, 5, 6])
          (.big [2, 5, 6, 7] [1, 2, 3, 1] 3 0)
          (.big [5, 6, 7] [2] 1 0))
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.big [0, 1, 3, 4, 5, 7] [0, 3, 2, 1, 5, 3, 0, 4, 5] 4 2)
          (.big [0, 1, 3, 5, 6, 7] [0, 3, 2, 5, 4, 0, 1, 5] 2 1)
          (.big [0, 2, 5, 6, 7] [0, 2, 4, 3] 4 1)
          (.big [0, 5, 6, 7] [0, 1] 3 2))
        (.big [0, 2, 5, 7] [0, 3, 2] 3 1)
        (.big [0, 5, 7] [0] 2 1))
      (.big [0, 2, 3, 4, 7] [0, 2, 4, 3] 4 1)
      (.big [0, 3, 4, 7] [0, 1] 3 2))
    (.big [0, 2, 3, 7] [0, 3, 2] 3 1)
    (.big [0, 3, 7] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, 0, -1]` is correct. -/
theorem check_extTreeSevenAffinePart19 :
    extTreeSevenAffinePart19.check (repRows .affineE₆)
      (ExceptionalType.rank .affineE₆) [.affineE₇, .ellipticE₆] [1, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, 0, 0]`. -/
def extTreeSevenAffinePart20 : ExtTree :=
  .branch
    (.branch
      (.big [3, 4, 7] [1] 2 0)
      (.big [3, 4, 7] [1] 2 0)
      (.big [3, 4, 7] [1, 0, 2] 1 0)
      (.big [3, 4, 7] [2] 1 0)
      (.big [3, 4, 7] [2] 1 0))
    (.branch
      (.big [3, 4, 7] [1] 2 0)
      (.branch
        (.big [0, 3, 4, 5, 7] [1, 2, 3] 4 0)
        (.big [0, 3, 4, 5, 7] [2, 1, 3, 4] 1 0)
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.big [3, 4, 6, 7] [1, 0, 3, 0] 3 2)
          (.big [0, 1, 3, 4, 5, 6, 7] [1, 0, 3, 6, 2, 4, 1] 5 4)
          (.big [3, 4, 6, 7] [1, 3, 0] 3 2)
          (.big [0, 5, 6, 7] [0, 1] 3 2))
        (.big [0, 4, 5, 7] [0, 3, 2] 3 1)
        (.big [0, 5, 7] [0] 2 1))
      (.branch
        (.big [0, 3, 5, 7] [1, 2, 3] 2 0)
        (.branch
          (.big [5, 6, 7] [1] 2 0)
          (.big [0, 3, 5, 6, 7] [1, 3, 2, 4] 2 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7] [2, 3, 5, 2, 1, 0, 7, 6, 0, 1, 4, 0, 2] 7 4)
          (.big [0, 3, 5, 6, 7] [1, 4, 2, 3] 2 0)
          (.big [5, 6, 7] [2] 1 0))
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.next .affineE₇ [7, 6, 0, 1, 2] [6, 5, 0, 1, 2, 7, 3, 4])
          (.big [0, 1, 2, 3, 4, 5, 6, 7] [5, 0, 6, 1, 3, 5, 4, 0, 2, 7, 5] 7 1)
          (.big [0, 1, 5, 6, 7] [0, 1, 2, 4, 3] 4 1)
          (.big [0, 5, 6, 7] [0, 1] 3 2))
        (.big [0, 1, 5, 7] [0, 1, 2, 3] 2 0)
        (.big [0, 5, 7] [0] 2 1))
      (.branch
        (.big [4, 5, 7] [2, 1] 2 0)
        (.big [3, 4, 5, 7] [0, 1, 3, 0] 3 2)
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.big [3, 4, 6, 7] [0, 1, 3, 0] 3 2)
          (.big [0, 1, 2, 3, 4, 5, 7] [5, 0, 3, 1, 6, 2, 4, 5, 6] 5 1)
          (.big [3, 4, 6, 7] [1, 0, 3, 1] 3 2)
          (.big [0, 5, 6, 7] [0, 1] 3 2))
        (.big [0, 1, 5, 7] [0, 1, 2, 3] 2 0)
        (.big [0, 5, 7] [0] 2 1))
      (.big [3, 4, 7] [2] 1 0))
    (.branch
      (.big [3, 4, 7] [1, 2] 1 0)
      (.branch
        (.big [4, 5, 7] [0, 2, 1] 2 0)
        (.branch
          (.big [5, 6, 7] [1] 2 0)
          (.big [4, 5, 6, 7] [0, 2, 3, 1] 3 0)
          (.next .affineE₇ [7, 4, 0, 1, 2] [4, 3, 0, 1, 2, 7, 5, 6])
          (.big [4, 5, 6, 7] [1, 2, 3, 1] 3 0)
          (.big [5, 6, 7] [2] 1 0))
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 5, 7] [0, 1, 3, 4, 0, 5, 2] 1 0)
          (.big [0, 1, 3, 5, 6, 7] [0, 2, 3, 1, 0, 5, 0] 5 4)
          (.big [0, 4, 5, 6, 7] [0, 2, 4, 3] 4 1)
          (.big [0, 5, 6, 7] [0, 1] 3 2))
        (.big [0, 4, 5, 7] [0, 3, 2] 3 1)
        (.big [0, 5, 7] [0] 2 1))
      (.branch
        (.branch
          (.big [5, 6, 7] [1] 2 0)
          (.big [5, 6, 7] [1] 2 0)
          (.big [5, 6, 7] [1, 0, 2] 1 0)
          (.big [5, 6, 7] [2] 1 0)
          (.big [5, 6, 7] [2] 1 0))
        (.branch
          (.big [5, 6, 7] [1] 2 0)
          (.big [0, 1, 3, 4, 5, 6, 7] [5, 1, 0, 4, 2, 6, 1, 2] 6 3)
          (.big [0, 1, 2, 3, 4, 5, 6, 7] [1, 3, 0, 5, 2, 4, 7, 0, 1, 3, 6, 0, 6] 7 0)
          (.big [0, 1, 3, 4, 5, 6, 7] [2, 0, 4, 2, 3, 1, 5, 6, 2] 6 3)
          (.big [5, 6, 7] [2] 1 0))
        (.branch
          (.big [5, 6, 7] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 7] [0, 4, 5, 1, 3, 0, 6, 2] 1 0)
          (.big [0, 1, 3, 5, 6, 7] [0, 3, 2, 1, 4, 5, 0] 5 4)
          (.big [0, 1, 5, 6, 7] [0, 1, 2, 4, 3] 4 1)
          (.big [0, 5, 6, 7] [0, 1] 3 2))
        (.big [0, 1, 3, 5, 7] [0, 1, 2, 3] 4 0)
        (.big [0, 5, 7] [0] 2 1))
      (.big [0, 1, 3, 4, 7] [0, 1, 2, 4, 3] 4 1)
      (.big [0, 3, 4, 7] [0, 1] 3 2))
    (.big [0, 1, 3, 7] [0, 1, 2, 3] 2 0)
    (.big [0, 3, 7] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, 0, 0]` is correct. -/
theorem check_extTreeSevenAffinePart20 :
    extTreeSevenAffinePart20.check (repRows .affineE₆)
      (ExceptionalType.rank .affineE₆) [.affineE₇, .ellipticE₆] [1, 0, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, 0, 1]`. -/
def extTreeSevenAffinePart21 : ExtTree :=
  .branch
    (.big [2, 3, 7] [2, 1] 2 0)
    (.branch
      (.big [3, 4, 7] [1] 2 0)
      (.big [2, 3, 4, 7] [2, 3, 1] 3 0)
      (.branch
        (.big [2, 5, 7] [2, 1] 2 0)
        (.branch
          (.big [5, 6, 7] [1] 2 0)
          (.big [2, 5, 6, 7] [2, 3, 1] 3 0)
          (.big [0, 1, 2, 3, 5, 6, 7] [4, 5, 6, 3, 1, 0, 2] 5 0)
          (.big [0, 3, 5, 6, 7] [1, 4, 2, 3] 2 0)
          (.big [5, 6, 7] [2] 1 0))
        (.big [0, 1, 2, 5, 7] [0, 1, 2, 4, 2] 4 3)
        (.big [0, 1, 2, 5, 7] [0, 1, 2, 4] 3 2)
        (.big [0, 5, 7] [0] 2 1))
      (.big [2, 3, 4, 7] [2, 1, 3, 2] 3 0)
      (.big [3, 4, 7] [2] 1 0))
    (.big [0, 1, 2, 3, 7] [0, 1, 2, 4, 2] 4 3)
    (.big [0, 1, 2, 3, 7] [0, 1, 2, 4] 3 2)
    (.big [0, 3, 7] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, 0, 1]` is correct. -/
theorem check_extTreeSevenAffinePart21 :
    extTreeSevenAffinePart21.check (repRows .affineE₆)
      (ExceptionalType.rank .affineE₆) [.affineE₇, .ellipticE₆] [1, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1, 0]`. -/
def extTreeSevenAffinePart22 : ExtTree :=
  .branch
    (.big [1, 2, 7] [1, 2] 1 0)
    extTreeSevenAffinePart19
    extTreeSevenAffinePart20
    extTreeSevenAffinePart21
    (.big [0, 1, 2, 7] [0, 1] 3 2)

/-- The part of the certificate for the new rows that begin with `[1, 0]` is correct. -/
theorem check_extTreeSevenAffinePart22 :
    extTreeSevenAffinePart22.check (repRows .affineE₆)
      (ExceptionalType.rank .affineE₆) [.affineE₇, .ellipticE₆] [1, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeSevenAffinePart19
    check_extTreeSevenAffinePart20
    check_extTreeSevenAffinePart21
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1, 1]`. -/
def extTreeSevenAffinePart23 : ExtTree :=
  .branch
    (.big [0, 1, 2, 7] [0, 3] 2 1)
    (.branch
      (.big [0, 1, 3, 7] [3, 0] 2 1)
      (.branch
        (.big [3, 4, 7] [1] 2 0)
        (.big [0, 1, 4, 7] [0, 3, 1] 3 2)
        (.branch
          (.big [0, 1, 5, 7] [3, 0] 2 1)
          (.branch
            (.big [5, 6, 7] [1] 2 0)
            (.big [0, 1, 6, 7] [0, 3, 1] 3 2)
            (.big [0, 1, 3, 5, 6, 7] [3, 4, 2, 5, 0, 1] 4 0)
            (.big [0, 1, 6, 7] [0, 1, 3, 1] 3 2)
            (.big [5, 6, 7] [2] 1 0))
          (.big [0, 1, 5, 7] [0, 1, 2, 3] 1 0)
          (.big [0, 1, 5, 7] [0, 1, 2] 3 0)
          (.big [0, 5, 7] [0] 2 1))
        (.big [0, 1, 4, 7] [0, 1, 3, 1] 3 2)
        (.big [3, 4, 7] [2] 1 0))
      (.big [0, 1, 3, 7] [0, 1, 2, 3] 1 0)
      (.big [0, 1, 3, 7] [0, 1, 2] 3 0)
      (.big [0, 3, 7] [0] 2 1))
    (.big [0, 1, 2, 7] [0, 1, 3] 2 1)
    (.big [0, 1, 2, 7] [0, 1] 3 2)
    (.big [1, 2, 7] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1, 1]` is correct. -/
theorem check_extTreeSevenAffinePart23 :
    extTreeSevenAffinePart23.check (repRows .affineE₆)
      (ExceptionalType.rank .affineE₆) [.affineE₇, .ellipticE₆] [1, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[1]`. -/
def extTreeSevenAffinePart24 : ExtTree :=
  .branch
    (.branch
      (.big [1, 2, 7] [1] 2 0)
      (.big [1, 2, 7] [1] 2 0)
      (.big [1, 2, 7] [1, 0, 2] 1 0)
      (.big [1, 2, 7] [2] 1 0)
      (.big [1, 2, 7] [2] 1 0))
    extTreeSevenAffinePart18
    extTreeSevenAffinePart22
    extTreeSevenAffinePart23
    (.big [0, 1, 7] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1]` is correct. -/
theorem check_extTreeSevenAffinePart24 :
    extTreeSevenAffinePart24.check (repRows .affineE₆)
      (ExceptionalType.rank .affineE₆) [.affineE₇, .ellipticE₆] [1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeSevenAffinePart18
    check_extTreeSevenAffinePart22
    check_extTreeSevenAffinePart23
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[2]`. -/
def extTreeSevenAffinePart25 : ExtTree :=
  .branch
    (.big [0, 1, 7] [2] 1 0)
    (.branch
      (.big [1, 2, 7] [1] 2 0)
      (.big [0, 1, 2, 7] [2, 3] 1 0)
      (.branch
        (.big [0, 3, 7] [2] 1 0)
        (.branch
          (.big [3, 4, 7] [1] 2 0)
          (.big [0, 3, 4, 7] [2, 3] 1 0)
          (.branch
            (.big [0, 5, 7] [2] 1 0)
            (.branch
              (.big [5, 6, 7] [1] 2 0)
              (.big [0, 5, 6, 7] [2, 3] 1 0)
              (.next .ellipticE₆ [] [7, 0, 1, 2, 3, 4, 5, 6])
              (.big [0, 6, 7] [0, 2, 0] 2 1)
              (.big [5, 6, 7] [2] 1 0))
            (.big [0, 5, 7] [0, 2] 1 0)
            (.big [0, 5, 7] [0] 2 1)
            (.big [0, 5, 7] [0] 2 1))
          (.big [0, 4, 7] [0, 2, 0] 2 1)
          (.big [3, 4, 7] [2] 1 0))
        (.big [0, 3, 7] [0, 2] 1 0)
        (.big [0, 3, 7] [0] 2 1)
        (.big [0, 3, 7] [0] 2 1))
      (.big [0, 2, 7] [0, 2, 0] 2 1)
      (.big [1, 2, 7] [2] 1 0))
    (.big [0, 1, 7] [0, 2] 1 0)
    (.big [0, 1, 7] [0] 2 1)
    (.big [0, 1, 7] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[2]` is correct. -/
theorem check_extTreeSevenAffinePart25 :
    extTreeSevenAffinePart25.check (repRows .affineE₆)
      (ExceptionalType.rank .affineE₆) [.affineE₇, .ellipticE₆] [2] = true :=
  by decide +kernel

/-- The certificate for the one-vertex extensions of the representative of type affine `E₆`. -/
def extTreeSevenAffine : ExtTree :=
  .branch
    (.branch
      (.big [0, 1, 7] [1] 2 0)
      (.big [0, 1, 7] [1] 2 0)
      (.big [0, 1, 7] [1, 0, 2] 1 0)
      (.big [0, 1, 7] [2] 1 0)
      (.big [0, 1, 7] [2] 1 0))
    extTreeSevenAffinePart1
    extTreeSevenAffinePart14
    extTreeSevenAffinePart24
    extTreeSevenAffinePart25

/-- The certificate for the one-vertex extensions of type affine `E₆` is correct. -/
theorem check_extTreeSevenAffine :
    extTreeSevenAffine.check (repRows .affineE₆)
      (ExceptionalType.rank .affineE₆) [.affineE₇, .ellipticE₆] [] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeSevenAffinePart1
    check_extTreeSevenAffinePart14
    check_extTreeSevenAffinePart24
    check_extTreeSevenAffinePart25

end Cluster.Quiv
